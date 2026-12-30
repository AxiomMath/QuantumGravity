import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingFinalWindow
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingConjugatePolar

/-! Polar normalization of the final kinetic shell without a dimension
loss, on the same original coherent coefficient space. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingWindowPolar

open QG.Canonical.BodyPlacement (Supported RotationSinglet)
open PressureFillingFinalWindow (windowOp windowOp_norm windowOp_supported windowOp_singlet windowOp_error)
open PressureFillingConjugatePolar (polar_correction)
open ContinuousLinearMap

variable {c : Constants} (x : Realized c) {H : Hilbert}

/-- A contractive shell cut with uniform small norm loss can be fully
polarized. The inverse acts on the same carrier with the stated norm,
and every column of the isometry belongs to the exact supported shell. -/
theorem windowOp_polar (U : Iso H x.H) {e σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hε₁ : 2 * ε < 1) (hLoss : ∀ u, ‖U u - windowOp x e σ (U u)‖ ≤ ε * ‖u‖)
    {test : ∀ n, Shell n → Spins n → Prop} (hTest : ∀ u, Supported x (U u) test)
    (hSpin : ∀ u, RotationSinglet x (U u)) :
    ∃ (R : Op H) (W : Iso H x.H), ‖R‖ ≤ (1 - ε)⁻¹ ∧
      (∀ u, W u = windowOp x e σ (U (R u))) ∧
      (∀ u, ‖W u - U u‖ ≤ 3 * ε * ‖u‖) ∧
      (∀ u, RotationSinglet x (W u) ∧ Supported x (W u) (fun n k j => test n k j ∧
        |BH.Body.energy c k - e| < σ ∧ ‖BH.Body.momentum c k‖ < σ)) := by
  let I := U.toContinuousLinearMap
  let V := (windowOp x e σ).comp I
  have hI : ‖I‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun v => by simp [I])
  have hV : ‖V‖ ≤ 1 := (opNorm_comp_le _ _).trans
    ((mul_le_mul (windowOp_norm x e σ) hI (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hDist : ‖V - I‖ ≤ ε := by
    apply opNorm_le_bound _ hε
    intro u
    change ‖windowOp x e σ (U u) - U u‖ ≤ _
    rw [norm_sub_rev]
    exact hLoss u
  have hGram : ‖V.adjoint.comp V - 1‖ ≤ 2 * ε := by
    have hEq : V.adjoint.comp V - 1 =
        V.adjoint.comp (V - I) + (V.adjoint - I.adjoint).comp I := by
      have hId : I.adjoint.comp I = 1 := (norm_map_iff_adjoint_comp_self I).mp U.norm_map
      rw [← hId, comp_sub, sub_comp]
      abel
    rw [hEq]
    calc
      _ ≤ ‖V.adjoint.comp (V - I)‖ + ‖(V.adjoint - I.adjoint).comp I‖ := norm_add_le _ _
      _ ≤ ‖V.adjoint‖ * ‖V - I‖ + ‖V.adjoint - I.adjoint‖ * ‖I‖ :=
        add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _ ≤ ε + ε := by
        rw [← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        exact add_le_add ((mul_le_mul hV hDist (norm_nonneg _) zero_le_one).trans_eq (one_mul ε))
          ((mul_le_mul hDist hI (norm_nonneg _) hε).trans_eq (mul_one ε))
      _ = _ := (two_mul ε).symm
  obtain ⟨R, W, _, _, _, hW, hPolar⟩ := polar_correction V hε₁ hGram
  have hWu (u : H.E) : W u = windowOp x e σ (U (R u)) := DFunLike.congr_fun hW u
  have hεpos : 0 < 1 - ε := by linarith
  refine ⟨R, W, ?_, hWu, ?_, ?_⟩
  · apply opNorm_le_bound _ (inv_nonneg.mpr hεpos.le)
    intro u
    apply (le_inv_mul_iff₀ hεpos).mpr
    have hb := norm_le_insert' (U (R u)) (W u)
    have he := hLoss (R u)
    rw [← hWu u] at he
    rw [W.norm_map, U.norm_map] at hb
    nlinarith only [hb, he]
  · intro u
    have h := (W.toContinuousLinearMap - V).le_of_opNorm_le hPolar u
    change ‖W u - windowOp x e σ (U u)‖ ≤ _ at h
    calc
      _ ≤ ‖W u - windowOp x e σ (U u)‖ + ‖windowOp x e σ (U u) - U u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (2 * ε) * ‖u‖ + ε * ‖u‖ := add_le_add h (by rw [norm_sub_rev]; exact hLoss u)
      _ = _ := by ring
  · intro u
    rw [hWu]
    exact ⟨windowOp_singlet x e σ (hSpin (R u)), windowOp_supported x hσ (hTest (R u))⟩

end QG.Scalar.Binding.PressureFillingWindowPolar
