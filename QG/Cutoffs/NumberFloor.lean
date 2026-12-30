import QG.Cutoffs.NormLimit
import QG.Oscillator.Wall

/-! Coercivity retained from any earlier completed block. A common
quadratic lower bound in one number graph controls all the raw
resolvents, even when the degree of the wall grows. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Geometry

variable {H : Hilbert} {n : ℕ} {hbar σ : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc n} {k : ℕ}

def NumberFloor (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (k : ℕ) (σ : ℝ)
    (q : SymbolPoly n) : Prop :=
  ∀ p, σ * ‖core hh U (weight hh U (powerWeight k) p)‖^2 ≤
    (⟪core hh U p,core hh U (polyQuant hbar q p)⟫_ℂ).re

namespace NumberFloor

variable {q : SymbolPoly n}

theorem wall (h : NumberFloor hh U k σ q) (b : Series) (d : ℕ) (w : Wall) :
    NumberFloor hh U k σ (addWall b d w q) := by
  intro p
  rw [wall_quant_core,inner_add_right,Complex.add_re]
  refine (h p).trans (le_add_of_nonneg_right ?_)
  rw [weight_form]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (mul_nonneg (zero_le_one.trans w.property.1) (b.confine d).1.le)
      (radialEigen_nonneg hh _ _ _)) (sq_nonneg _)

theorem controls {T : PartialOp H} (h : NumberFloor hh U k σ q) (hσ : 0 < σ)
    (hc : OnCore T U hbar (fun f y => Represents U y (quantize hbar q f))) :
    ControlsNumber (numberOp hh U k) T (Real.sqrt σ)⁻¹ := by
  let i := core hh U
  let A := i.comp (polyQuant hbar q)
  let B := i.comp (weight hh U (powerWeight k))
  have hcore (p) : ‖B p‖ ≤ (Real.sqrt σ)⁻¹ * (‖A p‖ + ‖i p‖) := by
    have hp : σ * ‖B p‖^2 ≤ ‖i p‖ * ‖A p‖ :=
      (h p).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hσ)]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hσ.le, mul_comm _ σ]
    exact hp.trans (by nlinarith [sq_nonneg (‖A p‖ + ‖i p‖),sq_nonneg (‖A p‖ - ‖i p‖)])
  intro v u hg
  exact graph_transfer_of_core_bound (H := H) (K := H) (numberOp_closed hh U k)
    i A B (ContinuousLinearMap.id ℂ _) _ (numberOp_poly hh U k) hcore
    (((onCore_iff hh U T q).mp hc _ _).mp hg)

theorem bottom {g s : ℕ} {A : ScalarModel.Oscillator H hbar g s}
    (h : NumberFloor hh U k σ q) (hσ : 0 < σ)
    (hc : OnCore A.raw U hbar (fun f y => Represents U y (quantize hbar q f))) :
    0 ≤ A.bottom := by
  have he := core_closed hh U hc (S := {z | 0 ≤ (⟪z.1,z.2⟫_ℂ).re})
    (isClosed_le continuous_const (Complex.continuous_re.comp
      (continuous_fst.inner (𝕜 := ℂ) continuous_snd)))
    (fun p => (mul_nonneg hσ.le (sq_nonneg _)).trans (h p)) A.attained
  change 0 ≤ (⟪A.dyn.S.vacuum,A.bottom • A.dyn.S.vacuum⟫_ℂ).re at he
  rwa [← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    A.dyn.S.normalized,Complex.one_re,mul_one] at he

end NumberFloor
end QG.Cutoffs
