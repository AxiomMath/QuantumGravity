import QG.Scalar.Laboratory.Newton.Flow.NewtonMassCut
import QG.Scalar.Fields.Newton.Activation.NewtonDyadicNormalization

/-! Normalization and its energy derivative on the same finite near list. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Fields Scattering
open Canonical.CellRegion (scale)

set_option autoImplicit false

private theorem massCut_shell (c : Constants) {a L r z : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hz : 0 < z) :
    (L/r*z)^2 * newtonMassCut c a (L/r*z) =
      c.mass^2 * AnnularFrame.chi (L*z/(c.mass*a)/r)^2 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have harg : (L/r*z)/c.mass/a = L*z/(c.mass*a)/r := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [newtonMassCut, movingOrderedWaitTaylorMassProfile, harg]
  field_simp [hL.ne', hr.ne', hz.ne', hm.ne']

/-- The physical near sum is locally constant in energy on the list
selected at the base point. -/
theorem newton_mass_partition_eventually (c : Constants) {a e L : ℝ}
    (ha : 0 < a) (he : 0 < e) (hL : 0 < L) (hE : 2*(c.mass*a) < L*e)
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔
      L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) :
    (fun z => ∑ i ∈ I, (L/scale i*z)^2 * newtonMassCut c a (L/scale i*z))
      =ᶠ[𝓝 e] fun _ => c.mass^2 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hma := mul_pos hm ha
  have hs (i : ℕ) : 0 < scale i := by unfold scale; positivity
  have hLcont : Continuous (fun z : ℝ => L*z) := continuous_const.mul continuous_id
  filter_upwards [Ioo_mem_nhds (show e/2 < e by linarith) (show e < 2*e by linarith),
    hLcont.continuousAt.eventually (lt_mem_nhds hE)] with z hz hzE
  change 2*(c.mass*a) < L*z at hzE
  have hz₀ : 0 < z := (half_pos he).trans hz.1
  have hSquare := AnnularFrame.dyadic_squares 0 (L*z/(c.mass*a))
    (by simpa only [zero_add, pow_one, le_div_iff₀ hma] using hzE.le)
  simp only [Nat.zero_le, ite_true] at hSquare
  have hsum : ∑ i ∈ I, AnnularFrame.chi (L*z/(c.mass*a)/scale i)^2 = 1 := by
    rw [← hSquare]
    symm
    apply tsum_eq_sum
    intro i hi
    change AnnularFrame.chi (L*z/(c.mass*a)/scale i)^2 = 0
    suffices hzero : AnnularFrame.chi (L*z/(c.mass*a)/scale i) = 0 by rw [hzero]; norm_num
    by_contra hne
    obtain ⟨hlo, hhi⟩ := AnnularFrame.chi_support (subset_tsupport _ hne)
    rw [div_div] at hlo hhi
    have h₁ := (lt_div_iff₀ (mul_pos hma (hs i))).mp hlo
    have h₂ := (div_lt_iff₀ (mul_pos hma (hs i))).mp hhi
    have hzlo := mul_lt_mul_of_pos_left hz.1 hL
    have hzhi := mul_lt_mul_of_pos_left hz.2 hL
    exact hi ((hI i).mpr ⟨by linarith only [h₂, hzlo], by linarith only [h₁, hzhi]⟩)
  change (∑ i ∈ I, (L/scale i*z)^2 * newtonMassCut c a (L/scale i*z)) = _
  calc
    _ = ∑ i ∈ I, c.mass^2 * AnnularFrame.chi (L*z/(c.mass*a)/scale i)^2 :=
      Finset.sum_congr rfl fun i _ => massCut_shell c hL (hs i) hz₀
    _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- The finite near sum equals the squared mass, and the sum of its
energy derivatives on the same list is zero. -/
theorem newton_mass_partition (c : Constants) {a e L : ℝ}
    (ha : 0 < a) (he : 0 < e) (hL : 0 < L) (hE : 2*(c.mass*a) < L*e)
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔
      L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e)) :
    (∑ i ∈ I, (L/scale i*e)^2 * newtonMassCut c a (L/scale i*e)) = c.mass^2 ∧
      (∑ i ∈ I, let t := L/scale i
        t * (2*(t*e) * newtonMassCut c a (t*e) +
          (t*e)^2 * deriv (newtonMassCut c a) (t*e))) = 0 := by
  have hNear := newton_mass_partition_eventually c ha he hL hE I hI
  refine ⟨hNear.eq_of_nhds, ?_⟩
  have hCut (u : ℝ) : HasDerivAt (newtonMassCut c a) (deriv (newtonMassCut c a) u) u :=
    ((newton_mass_cut_smooth c a 1).differentiable (by norm_num) u).hasDerivAt
  have hProduct (u : ℝ) :
      HasDerivAt (fun v => v^2 * newtonMassCut c a v)
        (2*u * newtonMassCut c a u + u^2 * deriv (newtonMassCut c a) u) u := by
    have hSquare : HasDerivAt (fun v : ℝ => v^2) (2*u) u := by
      simpa using (hasDerivAt_id u).fun_pow 2
    exact hSquare.mul (hCut u)
  have hTerm (t : ℝ) :
      HasDerivAt (fun z => (t*z)^2 * newtonMassCut c a (t*z))
        (t * (2*(t*e) * newtonMassCut c a (t*e) +
          (t*e)^2 * deriv (newtonMassCut c a) (t*e))) e := by
    simpa only [Function.comp_def, id_eq, mul_one, one_mul, mul_comm t] using
      (hProduct (t*e)).comp e ((hasDerivAt_id e).const_mul t)
  have hSum := HasDerivAt.fun_sum (u := I) fun i _ => hTerm (L/scale i)
  exact hSum.unique ((hasDerivAt_const e (c.mass^2)).congr_of_eventuallyEq hNear)

end QG.Scalar.Laboratory
