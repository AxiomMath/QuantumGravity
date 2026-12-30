import QG.Oscillator.Wall
import QG.Spectral.Comparison
import QG.Cutoffs.Raw

/-! Norm resolvent comparison from a relative bound on the common Hermite core. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {hbar : ℝ} {g s : ℕ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {b : Series} {d : ℕ} {w : Wall} {q : SymbolPoly (g+s)}
    {A : ScalarModel.Oscillator H hbar g s}

/-- A relative Hermite-core bound against the original wall's number weight
controls both actual raw resolvents at i. -/
theorem WallLaw.resolvent_difference (hA : WallLaw hh U b d w q A.raw) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A' : ScalarModel.Oscillator H hbar g s) (q' : SymbolPoly (g+s)),
        OnCore A'.raw U hbar (fun f v => Represents U v (quantize hbar q' f)) →
        ∀ δ : ℝ, 0 ≤ δ →
          (∀ p, ‖core hh U (polyQuant hbar (Geometry.addWall b d w q) p) -
              core hh U (polyQuant hbar q' p)‖ ≤
            δ * ‖core hh U (weight hh U (powerWeight (d/2+1)) p)‖) →
          ‖ScalarModel.resolvent A' - ScalarModel.resolvent A‖ ≤ C * δ := by
  obtain ⟨K, hK, hcoercive⟩ := hA.coercive
  refine ⟨2 * K, by positivity, fun A' q' hA' δ hδ hdiff => ?_⟩
  have hres (x y : H.E) (hg : Graph A.raw x y) :
      ‖ScalarModel.resolvent A' (y - Complex.I • x) - x‖ ≤
        (2 * K) * δ * ‖y - Complex.I • x‖ := by
    apply core_closed hh U hA.onCore
      (S := {p | ‖ScalarModel.resolvent A' (p.2 - Complex.I • p.1) - p.1‖ ≤
        (2 * K) * δ * ‖p.2 - Complex.I • p.1‖})
      (isClosed_le (by fun_prop) (by fun_prop)) _ hg
    intro p
    let v := core hh U p
    let y₀ := core hh U (polyQuant hbar (Geometry.addWall b d w q) p)
    let y' := core hh U (polyQuant hbar q' p)
    let η := y₀ - Complex.I • v
    change ‖ScalarModel.resolvent A' η - v‖ ≤ (2 * K) * δ * ‖η‖
    have hparam : ‖η‖ ^ 2 = ‖v‖ ^ 2 + ‖y₀‖ ^ 2 :=
      normParameter (symmetricOfSelfAdjoint hA.selfAdjoint) (hA.graph p)
    have hv : ‖v‖ ≤ ‖η‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (hparam.symm ▸ le_add_of_nonneg_right (sq_nonneg ‖y₀‖))
    have hy₀ : ‖y₀‖ ≤ ‖η‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (hparam.symm ▸ le_add_of_nonneg_left (sq_nonneg ‖v‖))
    have hsum : ‖y₀‖ + ‖v‖ ≤ 2 * ‖η‖ := by linarith
    have hg' : Graph A'.raw v y' := core_graph hh U hA' p
    have hresidual : ‖ScalarModel.resolvent A' η - v‖ ≤ ‖ScalarModel.resolvent A'‖ * ‖y₀ - y'‖ := by
      simpa only [η, dist_eq_norm, sub_sub_sub_cancel_right] using
        (oscillatorInverse A').residual hg' η
    calc
      ‖ScalarModel.resolvent A' η - v‖ ≤ ‖y₀ - y'‖ :=
        hresidual.trans (mul_le_of_le_one_left (norm_nonneg _) (Cutoffs.rawResolventBound A'))
      _ ≤ δ * ‖core hh U (weight hh U (powerWeight (d/2+1)) p)‖ := hdiff p
      _ ≤ δ * (K * (‖y₀‖ + ‖v‖)) := mul_le_mul_of_nonneg_left (hcoercive p) hδ
      _ ≤ δ * (K * (2 * ‖η‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK.le) hδ
      _ = (2 * K) * δ * ‖η‖ := by ring
  apply (ScalarModel.resolvent A' - ScalarModel.resolvent A).opNorm_le_bound (by positivity)
  intro z
  simpa only [sub_apply, add_sub_cancel_right] using
    hres _ _ (Cutoffs.rawInverse A z)

end QG.Oscillator
