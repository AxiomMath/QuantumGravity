import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! The exact Wick entries on the fixed-total graph core determine the
physical group used by the adjustment, independently of its construction. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

variable {P : Four} {hP : P ∈ futureCone}
local notation "H" => fixedTotalOccupationSumHilbert P hP
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "Core" => fixedTotalFiniteOccupations P hP

/-- Two signed Stone groups with the same screened Wick matrix elements
on their common finite-occupation graph core give the same orbits. -/
theorem fixedTotalWickGroups_apply_eq (M : BlockLaw) {S T : Spectrum H}
    {G F : BoundedInteraction.Group H} (hG : Stone S G.U) (hF : Stone T F.U)
    (hSC : IsGraphCore S.operator Core) (hTC : IsGraphCore T.operator Core)
    (hSD : Core ≤ S.operator.domain) (hTD : Core ≤ T.operator.domain)
    (hS : ∀ u v : Core, ⟪v.val, S.operator ⟨u.val,hSD u.property⟩⟫_ℂ =
      fixedTotalOccupationCoreElement M u v)
    (hT : ∀ u v : Core, ⟪v.val, T.operator ⟨u.val,hTD u.property⟩⟫_ℂ =
      fixedTotalOccupationCoreElement M u v)
    (s : ℝ) (u : Fibre) : G.U s u = F.U s u := by
  have heq (u : Core) :
      S.operator ⟨u.val,hSD u.property⟩ = T.operator ⟨u.val,hTD u.property⟩ := by
    apply ext_inner_left ℂ
    intro v
    let a : Fibre := S.operator ⟨u.val,hSD u.property⟩
    let b : Fibre := T.operator ⟨u.val,hTD u.property⟩
    let E : Set Fibre := {v | ⟪v,a⟫_ℂ = ⟪v,b⟫_ℂ}
    have hE : IsClosed E := isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    exact closure_minimal (fun v hv => (hS u ⟨v,hv⟩).trans (hT u ⟨v,hv⟩).symm) hE
      (dense_fixedTotalFiniteOccupations P hP v)
  let E (R : Spectrum H) : Set (Fibre × Fibre) :=
    {z | z.1 ∈ (Core : Set Fibre) ∧ Graph R.operator z.1 z.2}
  have hCore : E S = E T := by
    ext ⟨v,w⟩
    constructor
    · rintro ⟨hv,hg⟩
      exact ⟨hv,hTD hv,(heq ⟨v,hv⟩).symm.trans (graphValue hg (hSD hv))⟩
    · rintro ⟨hv,hg⟩
      exact ⟨hv,hSD hv,(heq ⟨v,hv⟩).trans (graphValue hg (hTD hv))⟩
  have hGraph (v w : Fibre) (hv : Graph S.operator v w) : Graph T.operator v w := by
    have hs : (v,w) ∈ closure (E S) := (hSC v w).mp hv
    rw [hCore] at hs
    exact (hTC v w).mpr hs
  simpa only [one_mul,one_smul,one_apply_eq_self] using
    stone_group_intertwines hG hF (1 : Op H) 1
      (fun v w hv => by
        have h₁ : (1 : Op H) v = v := one_apply_eq_self v
        have h₂ : (1 : ℝ) • (1 : Op H) w = w := by
          change ((1 : ℝ) • w : Fibre) = w
          exact one_smul ℝ w
        exact h₁.symm ▸ h₂.symm ▸ hGraph v w hv) s u

end QG.Scalar.Scattering
