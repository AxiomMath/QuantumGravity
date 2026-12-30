import QG.Scalar.Integration.Placement.RegisteredSparePatch
import QG.Scalar.Fields.Returns.Sharp.SharpPrincipalGuard
import QG.Scalar.Integration.Placement.RegisteredFixedExtraction
import QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility
import QG.Scalar.Scattering.Transport.FieldPrincipalPlacement

/-! The principal guard and placement on the five- and six-leg vacancies. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Fields Scattering
open Canonical.BindingRanges
open QG.Scalar.Binding.BindingVacancyBanks (assignedVacancy)
open QG.Scalar.Microscopic.EmissionBanks (depthPatch)
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

private theorem count_lower_bound {n : ℕ} (k : Shell n) :
    Guard.A c k - n ≤ Guard.B c k := by
  calc
    _ = ∑ j, (rounded (frequency c (k j)) - 1) := by
      simp [Guard.A, sumEnergy, Finset.sum_sub_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      let t := rounded (frequency c (k j))
      have ht : 0 ≤ t := rounded_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      change t - 1 ≤ t ^ 2 / (1 + t)
      apply (le_div_iff₀ (by linarith only [ht])).mpr
      nlinarith only

private theorem sharp_rejects_small_count {n : ℕ} (hn : n ≤ 6) (k : Shell n)
    (s : Schedule) {base : ℝ} (hbase : 32 ≤ base) : ¬ Guard.sharp c s base J k := by
  intro h
  let a := Guard.A c k
  have ha : 32 ≤ a := hbase.trans h.1
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 32).trans_le ha
  have hroot : 2 ≤ a ^ (1/4 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) ha₀.le (by norm_num)]
    norm_num [Real.rpow_natCast]
    linarith only [ha]
  have hmul := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg ha₀.le (3/4 : ℝ))
  rw [← Real.rpow_add ha₀, show (3/4 : ℝ) + 1/4 = 1 by norm_num, Real.rpow_one] at hmul
  have hpow : a ^ (3/4 : ℝ) ≤ a / 2 := by linarith only [hmul]
  have hcount : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  have hB : a - n ≤ Guard.B c k := count_lower_bound k
  have hratio : 1 + Guard.B c k ≤ a ^ (3/4 : ℝ) := h.2.1
  linarith only [ha, hcount, hB, hratio, hpow]

/-- Every vacancy read lies in the kernel of the sharp principal guard
as soon as the high clock's floor reaches four. -/
theorem guard_zero (d : Canonical.BH.HighClock x f J) (floor : 4 ≤ d.s.floor)
    {U : Set ℝ} (V : Vacancy x U) {v : x.H.E} (hv : V.reads v) : d.data.guard.Pg v = 0 := by
  have hd : r 4 ≤ r d.s.floor := pow_le_pow_right₀ (by norm_num) floor
  have hbase : 32 ≤ d.data.guard.base := calc
    _ = 2 * r 4 := by norm_num [r]
    _ ≤ 2 * r d.s.floor := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ ≤ _ := d.data.guard.high.2.1
  apply sharp_principal_projection_zero d.data.guard
  intro n
  by_cases h5 : n = 5
  · exact Eventually.of_forall fun k _ _ => sharp_rejects_small_count (J := J) (by omega) k d.s hbase
  by_cases h6 : n = 6
  · exact Eventually.of_forall fun k _ _ => sharp_rejects_small_count (J := J) (by omega) k d.s hbase
  filter_upwards [hv.1 n h5 h6] with k hk σ hne
  exact (hne (congrFun hk σ)).elim

private theorem fixes_vacancy {d : Canonical.BH.HighClock x f J}
    (E : FieldPrincipalEnclosure d) (floor : 4 ≤ d.s.floor)
    {U : Set ℝ} (V : Vacancy x U) {v : x.H.E} (hv : V.reads v)
    (orthogonal : ∀ u ∈ E.generators, ⟪v,u⟫_ℂ = 0) : f.placement v = v := by
  apply E.rest v (guard_zero d floor V hv)
  apply apply_eq_zero_of_inner (x := x) E.project.1
  exact fun w => closure_span_pairing_left (E.span w) fun u hu => inner_eq_zero_symm.mp (orthogonal u hu)

/-- Orthogonality of the enclosing generators gives both the assigned
strip identity and the radial emission identity at depth zero. -/
theorem placement {d : Canonical.BH.HighClock x f J} (E : FieldPrincipalEnclosure d)
    (floor : 4 ≤ d.s.floor) {N : ℕ}
    (assigned : ∀ u ∈ E.generators, ∀ i ≥ N, ∀ m v,
      (assignedVacancy x i m 0).reads v → ⟪v,u⟫_ℂ = 0)
    (radial : ∀ u ∈ E.generators, ∀ j v,
      (depthPatch x (true,j) 0).reads v → ⟪v,u⟫_ℂ = 0) :
    RegisteredHead.OnStrips x N f.placement ∧
      ∀ j v, (depthPatch x (true,j) 0).reads v → f.placement v = v := by
  exact ⟨fun i hi m v hv => fixes_vacancy E floor _ hv (fun u hu => assigned u hu i hi m v hv),
    fun j v hv => fixes_vacancy E floor _ hv (fun u hu => radial u hu j v hv)⟩

/-- It suffices to choose each auxiliary generator off the scalar
vacancies or in a spare patch. Their linear combinations do not
have to be supported in a single patch. -/
theorem spare_placement {d : Canonical.BH.HighClock x f J} (E : FieldPrincipalEnclosure d)
    (floor : 4 ≤ d.s.floor) (N : ℕ)
    (spare : ∀ u ∈ E.generators, QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch x interval (spareLabel a)).reads u) :
    RegisteredHead.OnStrips x N f.placement ∧
      ∀ j v, (depthPatch x (true,j) 0).reads v → f.placement v = v :=
  placement E floor
    (fun u hu i _ => (spare_patch_orthogonal (spare u hu)).1 i)
    (fun u hu => (spare_patch_orthogonal (spare u hu)).2)

end QG.Scalar.Integration.RegisteredPrincipalVacancies
