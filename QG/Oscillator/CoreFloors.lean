import QG.Oscillator.MatrixFit

/-! The two Hermite inequalities and strict cap used before padding
in the fixed-span construction. -/
noncomputable section
open scoped InnerProductSpace
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n J r h : ℕ} {hbar a R ε b₀ κ : ℝ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n} {σ : Fin n → ℂ}
    {C : GraphConstants r} {d : Occupation n → ℝ} {K : Entries n} {f : Occupation n → ℂ}
    {P M : PhasePoly n} {A F : Spectrum H}

namespace MatrixFit

variable (hm : MatrixFit hh U σ J r h a R ε C d b₀ κ K f P M F A)
include hm

theorem core_floors (p : CorePoly n) :
    let v := core hh U p
    max (b₀ * (⟪v,core hh U (QG.Oscillator.weight hh U (fun m => (level m : ℝ)) p)⟫_ℂ).re)
      (κ * ‖v‖^2 + C.gap * (‖v‖^2 - ‖⟪core hh U (bandPoly hh U r f),v⟫_ℂ‖^2)) ≤
      (⟪v,core hh U (weyl hbar M p)⟫_ℂ).re := by
  have hg := columns_coreEntry hh U hm.law.form.columns p
  dsimp only
  rw [core_bandPoly]
  refine max_le ?_ (hm.ground.operator_gap _ _ hg)
  obtain ⟨y,hy,_⟩ := (rootSquare hm.law.form.nonnegative _ _).mp hg
  obtain ⟨z,hz,hbound⟩ := hm.sections.form_floor hm.law hm.band hy
  rw [rootNormPair hm.law.form.nonnegative hy hg,
    rootNormPair (number_nonnegative hh U) hz (weight_graph hh U _ p)] at hbound
  exact hbound

theorem core_energy :
    let q := bandPoly hh U r f
    (⟪core hh U q,core hh U (weyl hbar M q)⟫_ℂ).re = κ := by
  have hg := columns_coreEntry hh U hm.law.form.columns (bandPoly hh U r f)
  rw [core_bandPoly] at hg
  dsimp only
  rw [core_bandPoly,graphUnique hg hm.ground.eigen,← Complex.coe_smul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,hm.ground.unit]
  simp

theorem core_cap :
    let q := bandPoly hh U r f
    (⟪core hh U q,core hh U (weyl hbar M q)⟫_ℂ).re < κ + C.gap / 8 := by
  exact hm.core_energy.trans_lt (lt_add_of_pos_right κ (div_pos C.separated (by norm_num)))

end MatrixFit
end QG.Oscillator
