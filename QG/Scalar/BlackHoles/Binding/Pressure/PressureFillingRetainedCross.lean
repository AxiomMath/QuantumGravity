import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGatedCross
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance

/-! Rapid overlaps of the attained positive half with its transported real
mate, measured on the literal scalar-plus-TT position Hilbert sum. -/

noncomputable section

open QG.ScalarModel
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingRetainedCross

open PressureFillingSemiclassical (Spatial positiveSymbol positiveSymbol_smooth positiveSymbol_compact)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator)
open PressureFillingWeylProduct (weylPosition_adjoint_eq)
open PressureFillingWeylComposition (weylPosition_kernel_exists)
open PressureFillingWeylConjugateMotion (conjugateSymbol_smooth_compact positionMotion
  weylPosition_conjugate_intertwines)
open PressureFillingRetainedSupport (fillingTT_gate_adjoint)
open PressureFillingGatedCross (diagonal diagonal_apply filling_gate_square_cross filling_retained_factor)
open PressureFillingGateCovariance (componentMotion componentRealMate componentMotion_apply_spinFirst
  componentRealMate_apply componentSpin componentSpin_apply componentSpin_norm componentRealMate_norm
  componentGate_commutes_motion componentGate_commutes_realMate)

private theorem diagonal_adjoint (T : Spatial →L[ℂ] Spatial) (hT : T.adjoint = T) :
    (diagonal T).adjoint = diagonal T := by
  ext u : 1
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, diagonal_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ContinuousLinearMap.adjoint_inner_left, hT]

private theorem diagonal_spin_commutes (R : Space3 ≃ₗᵢ[ℝ] Space3) (S : Spatial →L[ℂ] Spatial)
    (u : ComponentSpace Component) : componentSpin R (diagonal S u) = diagonal S (componentSpin R u) := by
  apply PiLp.ext
  intro i
  simp only [componentSpin_apply, diagonal_apply, map_sum, map_smul]

/-- On the attained retained subspace of the original Gram, the overlap
with a rigid motion of its real mate is rapidly small at every order.
The constant is uniform in the retained carrier, both vectors and the
allowed rotations and translations. -/
theorem filling_retained_motion_mate_cross {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 < δ) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (N : ℕ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ W : FillingOperators b α β δ ε αGate βGate d K,
      ∀ (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E),
      (∀ x, (D x : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) x) →
      ‖D.symm.toContinuousLinearMap‖ ≤ 2 →
      ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) (y : Space3), ‖y‖ * (β + 1) ≤ δ / 2 →
      ∀ u v : E, ‖⟪(u : ComponentSpace Component), componentMotion R y (componentRealMate v)⟫_ℂ‖ ≤
        C / K ^ N * ‖u‖ * ‖v‖ := by
  obtain ⟨M, hM, hFactor⟩ := filling_retained_factor hb hα hβ hε hαGate hβGate hd
  obtain ⟨B, hB, hCross⟩ := filling_gate_square_cross (α := α) hb hβ hδ hε hαGate hβGate hd N
  refine ⟨B * M ^ 2, by positivity, ?_⟩
  intro K hK W E D hD hInverse R y hy u v
  obtain ⟨T, hT, p, hp, hU⟩ := hFactor K hK W E D hD hInverse u
  obtain ⟨T', hT', q, hq, hV⟩ := hFactor K hK W E D hD hInverse v
  have ha := positiveSymbol_smooth b α β δ ε
  have hca := positiveSymbol_compact (α := α) (δ := δ) hb hβ hε
  obtain ⟨ha', hca'⟩ := conjugateSymbol_smooth_compact ha hca
  obtain ⟨S, hS⟩ := weylPosition_kernel_exists ha' hca' hK
  let G := componentOperator W.gate
  let z := componentSpin R (componentRealMate q)
  let P := diagonal ((positionMotion R y).toContinuousLinearMap.comp S)
  let L := (diagonal T).comp (G.comp (G.comp P))
  have hG : G.adjoint = G := fillingTT_gate_adjoint W
  have hTadj : T.adjoint = T := weylPosition_adjoint_eq (fun a => by simp [positiveSymbol]) K hT
  have hMate : componentRealMate (diagonal T' q) = diagonal S (componentRealMate q) := by
    apply PiLp.ext
    intro i
    rw [componentRealMate_apply, diagonal_apply, diagonal_apply, componentRealMate_apply]
    exact (weylPosition_conjugate_intertwines ha hca hK hT' hS (q i)).symm
  have hMotion (w : ComponentSpace Component) :
      componentMotion R y (G w) = G (componentMotion R y w) := by
    have h := congrFun (congrArg DFunLike.coe (componentGate_commutes_motion W.gate_read R y)) w
    exact h.symm
  have hTransport : componentMotion R y (diagonal S (componentRealMate q)) = P z := by
    apply PiLp.ext
    intro i
    rw [componentMotion_apply_spinFirst, diagonal_spin_commutes, diagonal_apply, diagonal_apply]
    rfl
  have hV' : componentMotion R y (componentRealMate v) = G (P z) := by
    rw [hV, ← componentGate_commutes_realMate W.gate_read (diagonal T' q), hMotion, hMate, hTransport]
  have hPair : ⟪(u : ComponentSpace Component), componentMotion R y (componentRealMate v)⟫_ℂ =
      ⟪p, L z⟫_ℂ := by
    rw [hU, hV']
    change ⟪G (diagonal T p), G (P z)⟫_ℂ = _
    calc
      _ = ⟪diagonal T p, G (G (P z))⟫_ℂ := by
        simpa only [hG] using G.adjoint_inner_left (G (P z)) (diagonal T p)
      _ = ⟪p, L z⟫_ℂ := by
        change ⟪diagonal T p, G (G (P z))⟫_ℂ = ⟪p, diagonal T (G (G (P z)))⟫_ℂ
        simpa only [diagonal_adjoint T hTadj] using
          (diagonal T).adjoint_inner_left (G (G (P z))) p
  have hL : ‖L‖ ≤ B / K ^ N := hCross K hK W T S hT hS R y hy
  have hz : ‖z‖ ≤ M * ‖v‖ := by
    dsimp only [z]
    rw [componentSpin_norm, componentRealMate_norm]
    exact hq
  rw [hPair]
  calc
    ‖⟪p, L z⟫_ℂ‖ ≤ ‖p‖ * ‖L z‖ := norm_inner_le_norm _ _
    _ ≤ (M * ‖u‖) * (B / K ^ N * (M * ‖v‖)) :=
      mul_le_mul hp ((L.le_of_opNorm_le hL z).trans
        (mul_le_mul_of_nonneg_left hz (by positivity))) (norm_nonneg _) (by positivity)
    _ = B * M ^ 2 / K ^ N * ‖u‖ * ‖v‖ := by ring

end QG.Scalar.Binding.PressureFillingRetainedCross
