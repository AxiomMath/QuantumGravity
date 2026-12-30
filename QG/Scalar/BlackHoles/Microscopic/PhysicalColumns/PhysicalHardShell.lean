import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellMean
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! The ordinary eight-scalar hard factor with the canonical inward phase. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalHardShell

open PhysicalHardShellCutoffs PhysicalHardShellMean
open QG.Canonical
open private vacancyScalarSector_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

private theorem energy_rotate (c : Constants) (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 8) :
    Body.energy c (vacancyShellIsometry R 8 k) = Body.energy c k :=
  congrArg Prod.fst (vacancyTotals_isometry c R k)

private theorem coefficient_continuous (c : Constants) (b : Radius) {g : Shell 8 → ℝ}
    (hg : Continuous g) : Continuous (ReferenceShell.coefficient c b g) := by
  unfold ReferenceShell.coefficient cis Body.energy frequency
  fun_prop

private theorem coefficient_compact (c : Constants) (b : Radius) {g : Shell 8 → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (ReferenceShell.coefficient c b g) := by
  have hc : HasCompactSupport (fun k => (g k : ℂ)) :=
    hg.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact hc.mul_left

private theorem coefficient_norm (c : Constants) (b : Radius) (g : Shell 8 → ℝ) (k : Shell 8) :
    ‖ReferenceShell.coefficient c b g k‖ = |g k| := by
  rw [ReferenceShell.coefficient, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- The exact Cartesian reference coefficient defines an ordinary unit Fock
vector, with its canonical phase, scalar component, and rest rotation. -/
theorem exists_of_centered_coefficient {c : Constants} (x : Realized c) (b : Radius)
    {m τ C : ℝ} {g : Shell 8 → ℝ} (G : Centered c m τ C g) :
    ∃ v : x.H.E, BodyPlacement.Hard x b m τ C v ∧
      ∀ᵐ k ∂volume, ∀ σ, x.F.wave 8 v k σ =
        if ∀ j, σ j = sc then ReferenceShell.coefficient c b g k else 0 := by
  let f := ReferenceShell.coefficient c b g
  have hLp : MemLp f 2 volume :=
    (coefficient_continuous c b G.smooth.continuous).memLp_of_hasCompactSupport
      (coefficient_compact c b G.compact)
  have hperm (p : Equiv.Perm (Fin 8)) (k : Shell 8) : f (k ∘ p) = f k := by
    simp only [f, ReferenceShell.coefficient, energy_perm, G.perm]
  obtain ⟨v, hv, hn⟩ := vacancyFock_singleSector x.F (vacancyScalarSector_valid hLp hperm)
  have hfixed : BodyPlacement.RotationSinglet x v := by
    intro A hA
    apply vacancyFock_boost_singleScalar x.F A hA hv hv hn hn
    apply Eventually.of_forall
    intro k
    simp only [f, ReferenceShell.coefficient, energy_rotate, G.rotate]
  have hunit : ‖v‖ = 1 := by
    have hcoeff (k : Shell 8) : star (f k) * f k = ((g k ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        coefficient_norm, sq_abs]
    have hinner := vacancyFock_pairing x.F hv hv hn
    rw [vacancyScalarSector_pairing] at hinner
    simp_rw [hcoeff] at hinner
    have hmass : (∫ k, ((g k ^ 2 : ℝ) : ℂ)) = 1 := by
      calc
        _ = (((∫ k, g k ^ 2) : ℝ) : ℂ) := integral_ofReal (f := fun k => g k ^ 2)
        _ = 1 := by rw [G.normalized, Complex.ofReal_one]
    have hs : ‖v‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner, hmass, RCLike.one_re]
    nlinarith [norm_nonneg v]
  have hwave : ∀ᵐ k ∂volume, ∀ σ, x.F.wave 8 v k σ =
      if ∀ j, σ j = sc then ReferenceShell.coefficient c b g k else 0 := by
    filter_upwards [hv] with k hk σ
    have he : (σ = vacancyScalarSpin 8) ↔ ∀ j, σ j = sc := by
      constructor
      · rintro rfl j
        rfl
      · exact funext
    simp only [hk, vacancyScalarSector, he, f]
  exact ⟨v, ⟨hfixed, hunit, hn, g, fun n => G.smooth.of_le (by simp), G.compact,
    G.support, G.normalized, G.energyMean, hwave⟩, hwave⟩

theorem exists_of_centered {c : Constants} (x : Realized c) (b : Radius)
    {m τ C : ℝ} {g : Shell 8 → ℝ} (G : Centered c m τ C g) :
    ∃ v : x.H.E, BodyPlacement.Hard x b m τ C v := by
  obtain ⟨v, hv, _⟩ := exists_of_centered_coefficient x b G
  exact ⟨v, hv⟩

/-- The canonical factor exists at every positive mass and every positive
support budget, with the actual ordinary mean centered at that mass. -/
theorem exists_hard {c : Constants} (x : Realized c) (b : Radius)
    {m τ C : ℝ} (hm : 0 < m) (hC : 0 < C) :
    ∃ v : x.H.E, BodyPlacement.Hard x b m τ C v := by
  obtain ⟨_, G⟩ := exists_centered c (τ := τ) hm hC
  exact exists_of_centered x b G

end QG.Scalar.Microscopic.PhysicalHardShell
