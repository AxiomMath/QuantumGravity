import QG.Scalar.Integration.Placement.RegisteredPrincipalVacancies
import QG.Scalar.Integration.Experiments.RegisteredPrincipalSquare

/-! The cut action and fixed sectors of the principal placement before exchange. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Fields Scattering
open Canonical.BindingRanges
open QG.Scalar.Microscopic.EmissionBanks (depthPatch)
open private fieldGuard_low fieldProjection_low from QG.Scalar.Scattering.Transport.FieldPrincipalRest
open private sharp_rejects_small_count from QG.Scalar.Integration.Placement.RegisteredPrincipalVacancies
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}

private theorem prior_vacancy_zero (g : Guard.Cut x s J) (floor : 4 ≤ s.floor)
    {U : Set ℝ} (P : Vacancy x U) {v : x.H.E} (hv : P.reads v) : g.Pg v = 0 := by
  have hFloor : r 4 ≤ r s.floor := pow_le_pow_right₀ (by norm_num) floor
  have hBase : 32 ≤ g.base := calc
    _ = 2 * r 4 := by norm_num [r]
    _ ≤ 2 * r s.floor := mul_le_mul_of_nonneg_left hFloor (by norm_num)
    _ ≤ _ := g.high.2.1
  apply sharp_principal_projection_zero g
  intro n
  by_cases h5 : n = 5
  · exact Eventually.of_forall fun k _ _ =>
      sharp_rejects_small_count (J := J) (by omega) k s hBase
  by_cases h6 : n = 6
  · exact Eventually.of_forall fun k _ _ =>
      sharp_rejects_small_count (J := J) (by omega) k s hBase
  filter_upwards [hv.1 n h5 h6] with k hk σ hn
  exact (hn (congrFun hk σ)).elim

/-- The sharp guard and the auxiliary generators give the principal displacement
cut action and the low occupation, square, strip and radial fixed sectors. -/
theorem prior_guards (g : Guard.Cut x s J) (hJ : 0 < J) (floor : 4 ≤ s.floor)
    (V : Unitary x.H x.H) (R : Op x.H) (project : Body.project R) (apart : g.Pg * R = 0)
    (rest : ∀ v, g.Pg v = 0 → R v = 0 → V v = v)
    (S : Set x.H.E) (span : ∀ v, R v ∈ closure (Submodule.span ℂ S : Set x.H.E))
    (profiles : ∀ k (l : Spins k), FieldCutProfiles x S l)
    (reserve : ∀ u ∈ S, Canonical.BodyPlacement.Supported x u
      (fun _ k _ => J/2 ≤ ∑ i, frequency c (k i) ^ 2))
    (spare : ∀ u ∈ S, QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves x u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch x interval (spareLabel a)).reads u)
    (N : ℕ) :
    FieldCutAction x (unitaryOp V - 1) ∧
      (∀ v, finiteCount x 2 v → V v = v) ∧
      (∀ v, SquareCap x (Real.sqrt (J/2)) v → V v = v) ∧
      RegisteredHead.OnStrips x N V ∧
      ∀ j v, (depthPatch x (true,j) 0).reads v → V v = v := by
  have hG : Body.project g.Pg := ⟨g.region.1, g.region.2.1⟩
  have hRG : R * g.Pg = 0 := by
    simpa only [star_mul, hG.1.star_eq, project.1.star_eq, star_zero] using congrArg star apart
  have hGsum : g.Pg * (g.Pg + R) = g.Pg := by rw [mul_add, hG.2, apart, add_zero]
  have hRsum : R * (g.Pg + R) = R := by rw [mul_add, hRG, project.2, zero_add]
  have hCut : FieldCutAction x (unitaryOp V - 1) := by
    apply FieldCutAction.of_rest V (hG.1.add project.1)
      ((FieldCutAction.guard g).add (FieldCutAction.of_profiles R S span profiles))
    intro v
    apply rest
    · rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hGsum v).symm
    · rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hRsum v).symm
  have hLow (v : x.H.E) (hv : finiteCount x 2 v) : V v = v := by
    apply rest v (fieldGuard_low g v hv)
    refine fieldProjection_low project.1 ?_ v hv
    intro w n hn
    refine (ae_all_iff.mpr fun l : Spins n => ?_).mono fun _ h => funext h
    obtain ⟨ι, _, D, B, _, _, hB, _, hS, _⟩ := profiles n l
    filter_upwards [fieldCut_span_support l (fun q => ∃ i, q ∈ D i) hS (span w)] with k hk
    by_contra h
    obtain ⟨i, _⟩ := hk h
    have hc : 3 ≤ n := by
      simpa only [Fintype.card_fin] using (hB i).trans (Finset.card_le_univ (B i))
    omega
  have hSquare (v : x.H.E) (hv : SquareCap x (Real.sqrt (J/2)) v) : V v = v := by
    have hRadius : (Real.sqrt (J/2)) ^ 2 = J/2 := Real.sq_sqrt (by linarith only [hJ])
    have hRadiusJ : (Real.sqrt (J/2)) ^ 2 ≤ J := by
      rw [hRadius]
      linarith only [hJ]
    apply rest v (SquareCap.guard_zero g hRadiusJ hv)
    apply apply_eq_zero_of_inner (x := x) project.1
    exact fun w => closure_span_pairing_left (span w) fun u hu =>
      hv.inner (by simpa only [hRadius] using reserve u hu)
  have hVacancy {U : Set ℝ} (P : Vacancy x U) {v : x.H.E} (hv : P.reads v)
      (orthogonal : ∀ u ∈ S, ⟪v,u⟫_ℂ = 0) : V v = v := by
    apply rest v (prior_vacancy_zero g floor P hv)
    apply apply_eq_zero_of_inner (x := x) project.1
    exact fun w => closure_span_pairing_left (span w) fun u hu =>
      inner_eq_zero_symm.mp (orthogonal u hu)
  exact ⟨hCut, hLow, hSquare,
    fun i _ m v hv => hVacancy _ hv (fun u hu => (spare_patch_orthogonal (spare u hu)).1 i m v hv),
    fun j v hv => hVacancy _ hv (fun u hu => (spare_patch_orthogonal (spare u hu)).2 j v hv)⟩

end QG.Scalar.Integration.RegisteredPrincipalVacancies
