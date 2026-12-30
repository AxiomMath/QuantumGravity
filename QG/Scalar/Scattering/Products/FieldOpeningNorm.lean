import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedAssociate
import QG.Scalar.Scattering.Products.OrderedFrameExtension
import QG.Scalar.Scattering.Products.OrderedVertex

/-! Controlling the merged contraction by tests of the opened column. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open ContinuousLinearMap (adjoint_comp adjoint_adjoint adjoint_inner_left adjoint_inner_right comp_apply)
open private config_total from QG.Boson.Removal.Extension

private theorem orderedFrame_map_norm_le {H : Hilbert} (S : Sectors H)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : H.E →L[ℂ] E) (hF : ∀ z, F (orderedCount S 1 z) = F z)
    {B : ℝ} (hB : 0 ≤ B) (hTest : ∀ u, ‖F (orderedPower S 1 u)‖ ≤ B * ‖u‖) :
    ‖F‖ ≤ 2 * B := by
  obtain ⟨D, hD, hSupport, hNorm⟩ := orderedFrameExtension S (fun u => F (orderedPower S 1 u))
    (fun u v => by rw [orderedPower_add, map_add])
    (fun t u => by rw [orderedPower_smul, pow_one, map_smul, Complex.coe_smul]) hB hTest
  have hEq : D = F := by
    apply onTotal (config_total S)
    intro u
    exact (hSupport _).symm.trans ((hD u).trans (hF _))
  rwa [hEq] at hNorm

private theorem opening_adjoint_project {H : Hilbert} (S : Sectors H) (T : Op H)
    {a b a' b' : H.E} (ha : orderedCount S 1 a = orderedCount S 1 a')
    (hb : orderedCount S 1 b = orderedCount S 1 b') :
    (orderedOpening S T).adjoint (orderedPure a b) =
      (orderedOpening S T).adjoint (orderedPure a' b') := by
  have hSplit :
      (orderedSplit S 1 1).adjoint (orderedPure a b) =
        (orderedSplit S 1 1).adjoint (orderedPure a' b') := by
    apply eqByTotal (config_total S)
    intro u
    have hProj (z : H.E) :
        ⟪orderedPower S 1 u, orderedCount S 1 z⟫_ℂ = ⟪orderedPower S 1 u, z⟫_ℂ := by
      rw [← adjoint_inner_left, orderedCount_adjoint, orderedCount_power]
    rw [adjoint_inner_right, adjoint_inner_right, orderedSplit_exp,
      orderedPure_inner, orderedPure_inner, ← hProj a, ← hProj b, ha, hb, hProj, hProj]
  simp only [orderedOpening, adjoint_comp, comp_apply, hSplit]

namespace OrderedVertex

variable {H : Hilbert} {c : Constants} {S : Sectors H} {A : Shear c} {T : Op H}

private theorem merge_opening_pair (hT : OrderedVertex S A T) (r : H.E)
    (u v : realFrameSpace) :
    ⟪orderedPower S 1 u, (orderedOpening S T).adjoint (orderedPure r (orderedPower S 1 v))⟫_ℂ =
      ⟪orderedPure (orderedPower S 1 u) (orderedPower S 1 v), orderedOpening S T r⟫_ℂ := by
  let Λ := orderedOpening S T
  let e := orderedPower S 1
  let F := (innerSL ℂ (Λ (e u))) ∘L (orderedSwap ∘L orderedInsert (e v))
  let G := (innerSL ℂ (orderedPure (e u) (e v))) ∘L Λ
  have hF (z : H.E) : F z = ⟪e u, Λ.adjoint (orderedPure z (e v))⟫_ℂ := by
    simp only [F, comp_apply, orderedInsert_apply, orderedSwap_pure, innerSL_apply_apply,
      adjoint_inner_right]
  have hG (z : H.E) : G z = ⟪orderedPure (e u) (e v), Λ z⟫_ℂ := rfl
  have hEq : F = G := by
    apply onTotal (config_total S)
    intro w
    let z := S.expVec (configuration w)
    have hProj : orderedCount S 1 (e w) = orderedCount S 1 z := orderedCount_power S 1 w
    calc
      F z = F (e w) := by
        rw [hF, hF, opening_adjoint_project S T hProj.symm rfl]
      _ = G (e w) := by
        rw [hF, hG, adjoint_inner_right, ← inner_conj_symm (Λ (e u)) (orderedPure (e w) (e v)),
          hT.opening, hT.opening, A.swap₁ u w v]
        simp [map_ofNat]
      _ = G z := by simp only [hG, Λ, e, z, orderedPower, orderedOpening, comp_apply, hT.input]
  exact (hF r).symm.trans ((DFunLike.congr_fun hEq r).trans (hG r))

/-- Real one-particle tests of an opened column control the merged
contraction on the full complex Fock space. -/
theorem merge_test_norm (hT : OrderedVertex S A T) (r : H.E) {C : ℝ} (hC : 0 ≤ C)
    (hTest : ∀ u v : realFrameSpace,
      ‖⟪orderedPure (orderedPower S 1 u) (orderedPower S 1 v), orderedOpening S T r⟫_ℂ‖
        ≤ C * ‖u‖ * ‖v‖) :
    ‖(orderedOpening S T).adjoint ∘L orderedInsert r‖ ≤ 4 * C := by
  let Λ := orderedOpening S T
  let e := orderedPower S 1
  let P := orderedCount S 1
  let L := Λ.adjoint ∘L orderedInsert r
  have hAdjSupport (z : H.E) : L.adjoint (P z) = L.adjoint z := by
    simp only [L, Λ, P, adjoint_comp, adjoint_adjoint, comp_apply, orderedOpening, hT.input]
  have hSupport (z : H.E) : L (P z) = L z := by
    have hProj : P (P z) = P z := by
      change orderedCount S 1 (orderedCount S 1 z) = orderedCount S 1 z
      rw [orderedCount_count, ite_eq_left rfl]
    exact opening_adjoint_project S T rfl hProj
  have hBound (v : realFrameSpace) : ‖L (e v)‖ ≤ (2 * C) * ‖v‖ := by
    let Q := innerSL ℂ (L (e v))
    have hQ (z : H.E) : Q (P z) = Q z := by
      simp only [Q, innerSL_apply_apply, ← adjoint_inner_right L, hAdjSupport]
    have hFrame (u : realFrameSpace) : ‖Q (e u)‖ ≤ (C * ‖v‖) * ‖u‖ := by
      change ‖⟪L (e v), e u⟫_ℂ‖ ≤ _
      rw [norm_inner_symm]
      change ‖⟪e u, Λ.adjoint (orderedPure r (e v))⟫_ℂ‖ ≤ _
      rw [merge_opening_pair hT r u v, mul_right_comm]
      exact hTest u v
    have hNorm := orderedFrame_map_norm_le S Q hQ (mul_nonneg hC (norm_nonneg v)) hFrame
    rw [innerSL_apply_norm, ← mul_assoc] at hNorm
    exact hNorm
  have hNorm := orderedFrame_map_norm_le S L hSupport (mul_nonneg (by norm_num) hC) hBound
  change ‖L‖ ≤ 4 * C
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using hNorm

/-- Unit-ball form of the real configuration test for the merged contraction. -/
theorem merge_test_norm_unit (hT : OrderedVertex S A T) (r : H.E) {C : ℝ} (hC : 0 ≤ C)
    (hTest : ∀ u v : realFrameSpace, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖⟪orderedPure (orderedPower S 1 u) (orderedPower S 1 v), orderedOpening S T r⟫_ℂ‖ ≤ C) :
    ‖(orderedOpening S T).adjoint ∘L orderedInsert r‖ ≤ 4 * C := by
  let e := orderedPower S 1
  let unit (u : realFrameSpace) := ‖u‖⁻¹ • u
  have hUnit (u : realFrameSpace) : ‖unit u‖ ≤ 1 := by
    by_cases hu : u = 0
    · simp [unit, hu]
    · change ‖‖u‖⁻¹ • u‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hScaled (u : realFrameSpace) : e u = (‖u‖ : ℂ) • e (unit u) := by
    have hBack : ‖u‖ • unit u = u := by
      by_cases hu : u = 0
      · simp [hu, unit]
      · change ‖u‖ • (‖u‖⁻¹ • u) = u
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    calc
      _ = e (‖u‖ • unit u) := congrArg e hBack.symm
      _ = _ := by simp only [e, orderedPower_smul, pow_one]
  apply hT.merge_test_norm r hC
  intro u v
  change ‖⟪orderedPure (e u) (e v), orderedOpening S T r⟫_ℂ‖ ≤ _
  have hTensor : orderedPure (e u) (e v) =
      ((‖u‖ * ‖v‖ : ℝ) : ℂ) • orderedPure (e (unit u)) (e (unit v)) := by
    rw [hScaled u, hScaled v]
    simp only [orderedPure, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      UniformSpace.Completion.coe_smul, smul_smul, Complex.ofReal_mul, mul_comm]
  rw [hTensor, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact (mul_le_mul_of_nonneg_left (hTest _ _ (hUnit _) (hUnit _))
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))).trans_eq (by ring)

end OrderedVertex

end QG.Scalar.Scattering
