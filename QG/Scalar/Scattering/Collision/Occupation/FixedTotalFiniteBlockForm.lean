import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoreLimit

/-! Assemble finitely many active arity limits on a fixed occupation input. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private fixedTotalLifted_eq_zero_of_incoming from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationPairing
open private occupationSumWave_ae_zero from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationCore
open private eventually_norm_sub_sum_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoreLimit

local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "RestCore" => fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future

private theorem fixedTotalCoreElement_eq_rectangular_sum (M : BlockLaw) {B : ℕ}
    (hB : ∀ a b, B < b → M (2+a) (2+b) = 0)
    {P : Four} {hP : P ∈ futureCone} (u v : fixedTotalFiniteOccupations P hP)
    {N : ℕ} (hu : ∀ m > N, u.val m = 0) :
    fixedTotalOccupationCoreElement M u v =
      ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (B+1),
        fixedTotalLifted M P a b n (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) := by
  let L := max (N+B) v.property.choose
  have hNL : N ≤ L := (Nat.le_add_right N B).trans (le_max_left _ _)
  have hu' (m) (hm : L < m) := hu m (hNL.trans_lt hm)
  have hv' (m) (hm : L < m) := v.property.choose_spec m ((le_max_right _ _).trans_lt hm)
  rw [fixedTotalOccupationCoreElement_eq M u v hu' hv']
  let F (n a b) := fixedTotalLifted M P a b n
    (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val)
  have hzero (n a b : ℕ) (h : N < a+n) : F n a b = 0 :=
    fixedTotalLifted_eq_zero_of_incoming M a b n P _ _
      (occupationSumWave_ae_zero u.val (a+n) (hu (a+n) h))
  have hzero' (n a b : ℕ) (h : B < b) : F n a b = 0 := by
    simp [F, fixedTotalLifted, fixedTotalEntry, hB a b h]
  change (∑ n ∈ Finset.range (L+1), ∑ a ∈ Finset.range (L-n+1), ∑ b ∈ Finset.range (L-n+1),
    F n a b) = _
  calc
    _ = ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (L-n+1), ∑ b ∈ Finset.range (L-n+1),
        F n a b := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
      intro n _ hn
      have hn' : N < n := Nat.lt_of_not_ge fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hzero n a b (by omega)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hL : N+B ≤ L := le_max_left _ _
      calc
        _ = ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (L-n+1), F n a b := by
          symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro a _ ha
          have ha' : N-n < a := Nat.lt_of_not_ge fun h =>
            ha (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
          exact Finset.sum_eq_zero fun b _ => hzero n a b (by omega)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
          intro b _ hb
          exact hzero' n a b (Nat.lt_of_not_ge fun h =>
            hb (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h)))

/-- A family of blocks with a finite outgoing arity range has a uniform form
limit on each core vector if the transported blocks do at each fixed arity
and spectator count. -/
theorem eventually_fixedTotalFiniteArityCore_formError {I : Type*} {f : Filter I}
    {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone)
    {M : I → BlockLaw} {M₀ : BlockLaw} {B : ℕ}
    (hB : ∀ x a b, B < b → M x (2+a) (2+b) = 0)
    (hB₀ : ∀ a b, B < b → M₀ (2+a) (2+b) = 0)
    (h : ∀ a b n (u : RestSum) (η : ℝ), 0 < η → ∀ᶠ x in f, ∀ v : RestSum,
      ‖fixedTotalLifted (M x) (P x) a b n
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (P x) (hP x) u))
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary (P x) (hP x) v)) -
        fixedTotalLifted M₀ Q a b n
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary Q hQ u))
          (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary Q hQ v))‖ ≤ η * ‖v‖)
    (u : RestCore) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in f, ∀ v : RestCore,
      ‖fixedTotalOccupationCoreElement (M x)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
          (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
        fixedTotalOccupationCoreElement M₀
          (fixedTotalQuarticPhysicalCoreVector Q hQ u)
          (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  obtain ⟨N, hN⟩ := u.property
  let F (L : BlockLaw) (R : Four) (hR : R ∈ futureCone) (n a b : ℕ) (v : RestCore) :=
    fixedTotalLifted L R a b n
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary R hR u.val))
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary R hR v.val))
  have he (L : BlockLaw) (hL : ∀ a b, B < b → L (2+a) (2+b) = 0)
      (R : Four) (hR : R ∈ futureCone) (v : RestCore) :
      fixedTotalOccupationCoreElement L
        (fixedTotalQuarticPhysicalCoreVector R hR u) (fixedTotalQuarticPhysicalCoreVector R hR v) =
        ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (B+1),
          F L R hR n a b v := by
    apply fixedTotalCoreElement_eq_rectangular_sum L hL
    intro m hm
    change fixedTotalOccupationSumUnitary R hR u.val m = 0
    rw [fixedTotalOccupationSumUnitary_apply, hN m hm]
    exact (fixedTotalOccupationUnitary m R hR).map_zero
  have hs : ∀ᶠ x in f, ∀ v : RestCore,
      ‖(∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (B+1),
          F (M x) (P x) (hP x) n a b v) -
        (∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (B+1),
          F M₀ Q hQ n a b v)‖ ≤ η * ‖v.val‖ := by
    refine eventually_norm_sub_sum_bound _ (fun v : RestCore => ‖v.val‖) _ _
      (fun n _ h₁ => ?_) (fun _ => norm_nonneg _) hη
    refine eventually_norm_sub_sum_bound _ (fun v : RestCore => ‖v.val‖) _ _
      (fun a _ h₂ => ?_) (fun _ => norm_nonneg _) h₁
    exact eventually_norm_sub_sum_bound _ (fun v : RestCore => ‖v.val‖) _ _
      (fun b δ hδ => (h a b n u.val δ hδ).mono fun _ hx v => hx v.val) (fun _ => norm_nonneg _) h₂
  filter_upwards [hs] with x hx
  intro v
  rw [he (M x) (hB x), he M₀ hB₀]
  exact hx v

end QG.Scalar.Scattering
