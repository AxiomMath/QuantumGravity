import QG.ScalarModel.Processes

/-! Four tested vectors suffice to recover commutant inclusion. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Approximate access on four prescribed vectors puts every operator in the
test commutant in the generated algebra. -/
theorem stationAccessDuality {H : Hilbert} (M N : Algebra H)
    (h : ∀ u : Fin 4 → H.E, ∀ δ > (0 : ℝ), ∃ F : Channel H H,
      Accessible (generated M) F.pull ∧ ∀ i j, ∀ T ∈ commutant N, ‖T‖ ≤ 1 →
        ‖⟪u i, (F.pull T - T) (u j)⟫_ℂ‖ ≤ δ) :
    commutant N ⊆ generated M := by
  have hUnit (X : Op H) (hX : X ∈ commutant N) (hNorm : ‖X‖ ≤ 1) : X ∈ generated M := by
    intro T hT
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    change ⟪x, X (T y)⟫_ℂ = ⟪x, T (X y)⟫_ℂ
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε hε
    let u : Fin 4 → H.E := ![x, T y, T.adjoint x, y]
    obtain ⟨F, hF, hApprox⟩ := h u (ε / 2) (half_pos hε)
    have hLeft : ‖⟪x, F.pull X (T y)⟫_ℂ - ⟪x, X (T y)⟫_ℂ‖ ≤ ε / 2 := by
      have he := hApprox 0 1 X hX hNorm
      change ‖⟪x, (F.pull X - X) (T y)⟫_ℂ‖ ≤ ε / 2 at he
      simpa only [sub_apply, inner_sub_right] using he
    have hRight : ‖⟪T.adjoint x, F.pull X y⟫_ℂ - ⟪T.adjoint x, X y⟫_ℂ‖ ≤ ε / 2 := by
      have he := hApprox 2 3 X hX hNorm
      change ‖⟪T.adjoint x, (F.pull X - X) y⟫_ℂ‖ ≤ ε / 2 at he
      simpa only [sub_apply, inner_sub_right] using he
    have hComm : Commute (F.pull X) T := hF X T hT
    have hMove : ⟪x, F.pull X (T y)⟫_ℂ = ⟪T.adjoint x, F.pull X y⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun A : Op H => ⟪x, A y⟫_ℂ) hComm.eq
    rw [← ContinuousLinearMap.adjoint_inner_left T]
    calc
      _ ≤ ‖⟪x, X (T y)⟫_ℂ - ⟪x, F.pull X (T y)⟫_ℂ‖ +
          ‖⟪x, F.pull X (T y)⟫_ℂ - ⟪T.adjoint x, X y⟫_ℂ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 + ε / 2 :=
        add_le_add ((norm_sub_rev _ _).trans_le hLeft) (hMove.symm ▸ hRight)
      _ = _ := by ring
  intro X hX
  by_cases hZero : X = 0
  · rw [hZero]
    exact fun T _ => Commute.zero_left T
  let z : ℂ := (‖X‖ : ℂ)
  let Y : Op H := z⁻¹ • X
  have hNormPos : 0 < ‖X‖ := norm_pos_iff.mpr hZero
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hNormPos.ne'
  have hY : Y ∈ commutant N := fun T hT => (hX T hT).smul_left _
  have hYNorm : ‖Y‖ ≤ 1 := by
    change ‖(‖X‖ : ℂ)⁻¹ • X‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNormPos.le,
      inv_mul_cancel₀ hNormPos.ne']
  have hScale : z • Y = X := by
    change z • (z⁻¹ • X) = X
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [← hScale]
  exact fun T hT => (hUnit Y hY hYNorm T hT).smul_left z

end QG.Scalar.Measurements.Stations
