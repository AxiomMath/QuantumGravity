import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

/-! The age guard, translating cut and old projection respect the
simultaneous spatial pullback and internal action. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical.Precut
open Canonical.BH.IdleLaw (RecoilTransform RecoilSpace)
open private recoilTurn recoilTurn_preserving recoil_action from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
open private precutLinear from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

set_option autoImplicit false
set_option maxHeartbeats 460000

variable {c : Constants} {x : Realized c} {H : Harmonics}
    {s : IdleLaw.Setting} {radial : ℝ → ℝ} {price : ℝ} {L : Finset Multiplet}
    (D : Data x H s radial price L) (U : Op x.H) (R : Space3 ≃ₗᵢ[ℝ] Space3)

private def turn (u : RecoilSpace x.H) : RecoilSpace x.H :=
  U.compLp (Lp.compMeasurePreserving (recoilTurn R) (recoilTurn_preserving R) u)

private theorem turn_ae (u : RecoilSpace x.H) :
    ∀ᵐ q : Four ∂volume, turn U R u q = U (u (recoilTurn R q)) := by
  let v := Lp.compMeasurePreserving (recoilTurn R) (recoilTurn_preserving R) u
  filter_upwards [U.coeFn_compLp v, Lp.coeFn_compMeasurePreserving u
    (recoilTurn_preserving R)] with q hv hu
  exact hv.trans (congrArg U hu)

private theorem precut_turn (hU : Commute D.fibre U) (u : RecoilSpace x.H) :
    D.apply (turn U R u) = turn U R (D.apply u) := by
  let T : RecoilTransform x.H := ⟨D.fourier, D.kernel⟩
  have hp := (recoilTurn_preserving R).quasiMeasurePreserving
  have guard : D.guarded (turn U R u) = turn U R (D.guarded u) := by
    apply Lp.ext
    filter_upwards [D.guarded_ae (turn U R u), turn_ae U R (D.guarded u),
      hp.ae (D.guarded_ae u), turn_ae U R u] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, U.map_smul_of_tower]
    rfl
  have fourier (v : RecoilSpace x.H) : T.fourier (turn U R v) = turn U R (T.fourier v) := by
    apply Lp.ext
    filter_upwards [recoil_action T U R (turn_ae U R v), turn_ae U R (T.fourier v)] with q h₁ h₂
    exact h₁.trans h₂.symm
  have back (v : RecoilSpace x.H) : T.fourier.symm (turn U R v) = turn U R (T.fourier.symm v) := by
    apply T.fourier.injective
    rw [T.fourier.apply_symm_apply, fourier, T.fourier.apply_symm_apply]
  have mask (v : RecoilSpace x.H) : retainFourier s (turn U R v) = turn U R (retainFourier s v) := by
    apply Lp.ext
    filter_upwards [retainFourier_ae s (turn U R v), turn_ae U R (retainFourier s v),
      hp.ae (retainFourier_ae s v), turn_ae U R v] with q h₁ h₂ h₃ h₄
    have mem : recoilTurn R q ∈ translatingWindow s ↔ q ∈ translatingWindow s := by
      simp only [translatingWindow, mem_ofPred_eq, recoilTurn, R.norm_map]
    rw [h₁, h₂, h₃]
    by_cases hq : q ∈ translatingWindow s
    · rw [indicator_of_mem hq, indicator_of_mem (mem.mpr hq), h₄]
    · rw [indicator_of_notMem hq, indicator_of_notMem (mt mem.mp hq), map_zero]
  have fibre (v : RecoilSpace x.H) : D.fibre.compLp (turn U R v) = turn U R (D.fibre.compLp v) := by
    apply Lp.ext
    filter_upwards [D.fibre.coeFn_compLp (turn U R v), turn_ae U R (D.fibre.compLp v),
      hp.ae (D.fibre.coeFn_compLp v), turn_ae U R v] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    exact DFunLike.congr_fun hU.eq _
  change D.fibre.compLp (T.fourier.symm (retainFourier s (T.fourier (D.guarded (turn U R u))))) =
    turn U R (D.fibre.compLp (T.fourier.symm (retainFourier s (T.fourier (D.guarded u)))))
  rw [guard, fourier, mask, back, fibre]

private theorem turn_sum_ae {ι : Type} [Fintype ι] (α : ι → ℂ) (u : ι → RecoilSpace x.H) :
    ∀ᵐ q : Four ∂volume, (∑ j, α j • turn U R (u j) : RecoilSpace x.H) q =
      ∑ j, α j • U (u j (recoilTurn R q)) := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => α j • turn U R (u j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (α j) (turn U R (u j))),
    ae_all_iff.mpr (fun j => turn_ae U R (u j))] with q h₁ h₂ h₃
  rw [h₁]
  exact Finset.sum_congr rfl fun j _ => by rw [h₂ j, Pi.smul_apply, h₃ j]

/-- The input may mix all old orientations. Apply the same physical
precut before the finite change of basis or after it. -/
theorem precut_mixed {ι : Type} [Fintype ι] (hU : Commute D.fibre U)
    (α : ι → ℂ) (u : ι → RecoilSpace x.H) (v : RecoilSpace x.H)
    (h : ∀ᵐ q : Four ∂volume, v q = ∑ j, α j • U (u j (recoilTurn R q))) :
    ∀ᵐ q : Four ∂volume, D.apply v q = ∑ j, α j • U (D.apply (u j) (recoilTurn R q)) := by
  have hv : v = ∑ j, α j • turn U R (u j) := by
    apply Lp.ext
    filter_upwards [h, turn_sum_ae U R α u] with q h₁ h₂
    exact h₁.trans h₂.symm
  have cut : D.apply v = ∑ j, α j • turn U R (D.apply (u j)) := by
    change precutLinear D v = _
    rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul]
      exact congrArg (α j • ·) (precut_turn D U R hU (u j))
  rw [cut]
  exact turn_sum_ae U R α (fun j => D.apply (u j))

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
