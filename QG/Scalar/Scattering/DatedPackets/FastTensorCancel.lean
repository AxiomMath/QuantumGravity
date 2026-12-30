import QG.Scalar.Scattering.DatedPackets.FittedCubicJetRotation
import QG.Boson.Symbol.Multilinear

/-! Simultaneous rotation and the two parity cancellations of the cubic jet. -/

noncomputable section
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Scattering
open Boson

set_option backward.isDefEq.respectTransparency false in
/-- Polarization transfers rotation invariance from the diagonal to all three jets. -/
theorem fastTensor_invariant (T : CubicRotation) (z : Fin 3 → CubicJet) :
    symmetrizedTrilinear cubicJetDifferential (fun i => T.jet (z i)) =
      symmetrizedTrilinear cubicJetDifferential z := by
  rw [← cube_alternating cubicJetDifferential (fun i => T.jet (z i)),
    ← cube_alternating cubicJetDifferential z]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← map_sum T.jet, T.cubic_differential]

section Coordinates

variable {E : Type*}

private theorem updateZero (a b c x : E) :
    Function.update (![a, b, c] : Fin 3 → E) 0 x = ![x, b, c] := by
  funext i
  fin_cases i <;> simp

private theorem updateOne (a b c x : E) :
    Function.update (![a, b, c] : Fin 3 → E) 1 x = ![a, x, c] := by
  funext i
  fin_cases i <;> simp

private theorem updateTwo (a b c x : E) :
    Function.update (![a, b, c] : Fin 3 → E) 2 x = ![a, b, x] := by
  funext i
  fin_cases i <;> simp

private theorem jetTuple (x : Fin 3 → E) : ![x 0, x 1, x 2] = x := by
  funext i
  fin_cases i <;> rfl

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (F : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ)

private theorem addZero (a b c x : E) :
    F ![a + x, b, c] = F ![a, b, c] + F ![x, b, c] := by
  simpa only [updateZero] using F.map_update_add ![a, b, c] 0 a x

private theorem addOne (a b c x : E) :
    F ![a, b + x, c] = F ![a, b, c] + F ![a, x, c] := by
  simpa only [updateOne] using F.map_update_add ![a, b, c] 1 b x

private theorem addTwo (a b c x : E) :
    F ![a, b, c + x] = F ![a, b, c] + F ![a, b, x] := by
  simpa only [updateTwo] using F.map_update_add ![a, b, c] 2 c x

private theorem subZero (a b c x : E) :
    F ![a - x, b, c] = F ![a, b, c] - F ![x, b, c] := by
  simpa only [updateZero] using F.map_update_sub ![a, b, c] 0 a x

private theorem subOne (a b c x : E) :
    F ![a, b - x, c] = F ![a, b, c] - F ![a, x, c] := by
  simpa only [updateOne] using F.map_update_sub ![a, b, c] 1 b x

private theorem subTwo (a b c x : E) :
    F ![a, b, c - x] = F ![a, b, c] - F ![a, b, x] := by
  simpa only [updateTwo] using F.map_update_sub ![a, b, c] 2 c x

private theorem evenTerms (v d : Fin 3 → E) :
    F (v + d) + F (v - d) =
      2 * (F v + F ![v 0, d 1, d 2] + F ![d 0, v 1, d 2] + F ![d 0, d 1, v 2]) := by
  rw [← jetTuple (v + d), ← jetTuple (v - d)]
  simp only [Pi.add_apply, Pi.sub_apply, addZero, addOne, addTwo, subZero, subOne, subTwo]
  rw [jetTuple]
  ring

private theorem telescope (v u : Fin 3 → E) :
    F v - F u = F ![v 0 - u 0, v 1, v 2] + F ![u 0, v 1 - u 1, v 2] +
      F ![u 0, u 1, v 2 - u 2] := by
  rw [← jetTuple v, ← jetTuple u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, subZero, subOne, subTwo]
  ring

private theorem cubeScale (c : ℂ) (v : Fin 3 → E) :
    F (fun i => c • v i) = c ^ 3 * F v := by
  simpa only [Fin.prod_univ_three, pow_succ, pow_zero, one_mul, smul_eq_mul] using
    F.map_smul_univ (fun _ => c) v

private theorem normTriple (a b c : E) :
    ‖F ![a, b, c]‖ ≤ ‖F‖ * (‖a‖ * ‖b‖ * ‖c‖) := by
  simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
    using F.le_opNorm ![a, b, c]

end Coordinates

set_option backward.isDefEq.respectTransparency false in
/-- The half-turn leaves only the terms with zero or two odd legs. The
quarter-turn supplies the same quadratic gain for the term with zero odd legs. -/
theorem fastTensor_cancel (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (H Q : CubicRotation) (z : Fin 3 → CubicJet) (δ : ℝ),
      0 ≤ δ →
      (∀ i, let v := z i + H.jet (z i)
            ‖v‖ ≤ C ∧ ‖Q.jet v‖ ≤ C ∧ ‖z i - H.jet (z i)‖ ≤ C * δ ∧
              ‖v + Q.jet v‖ ≤ C * δ ^ 2) →
      ‖symmetrizedTrilinear cubicJetDifferential z‖ ≤ B * δ ^ 2 := by
  let F := symmetrizedTrilinear cubicJetDifferential
  refine ⟨‖F‖ * C ^ 3, by positivity, ?_⟩
  intro H Q z δ hδ h
  let v : Fin 3 → CubicJet := fun i => z i + H.jet (z i)
  let d : Fin 3 → CubicJet := fun i => z i - H.jet (z i)
  let u : Fin 3 → CubicJet := fun i => -Q.jet (v i)
  let P : ℝ := ‖F‖ * C ^ 3 * δ ^ 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hv (i) : ‖v i‖ ≤ C := (h i).1
  have hu (i) : ‖u i‖ ≤ C := (norm_neg _).trans_le (h i).2.1
  have hd (i) : ‖d i‖ ≤ C * δ := (h i).2.2.1
  have hdiff (i) : ‖v i - u i‖ ≤ C * δ ^ 2 := by
    simpa only [u, sub_neg_eq_add] using (h i).2.2.2
  have hNorm (a b c : CubicJet) {A B D : ℝ}
      (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ D) :
      ‖F ![a, b, c]‖ ≤ ‖F‖ * (A * B * D) :=
    (normTriple F a b c).trans <| by
      have hA := (norm_nonneg a).trans ha
      have hB := (norm_nonneg b).trans hb
      gcongr
  have hvp : v + d = fun i => (2 : ℂ) • z i := by
    funext i
    change z i + H.jet (z i) + (z i - H.jet (z i)) = (2 : ℂ) • z i
    rw [two_smul]
    abel
  have hvm : v - d = fun i => (2 : ℂ) • H.jet (z i) := by
    funext i
    change z i + H.jet (z i) - (z i - H.jet (z i)) = (2 : ℂ) • H.jet (z i)
    rw [two_smul]
    abel
  have hHz : F (fun i => H.jet (z i)) = F z := fastTensor_invariant H z
  have hQv : F (fun i => Q.jet (v i)) = F v := fastTensor_invariant Q v
  have hEven := evenTerms F v d
  rw [hvp, hvm, cubeScale F 2 z, cubeScale F 2 (fun i => H.jet (z i)), hHz] at hEven
  have hFz : 8 * F z =
      F v + F ![v 0, d 1, d 2] + F ![d 0, v 1, d 2] + F ![d 0, d 1, v 2] := by
    linear_combination (1 / 2 : ℂ) * hEven
  have hFu : F u = -F v := by
    change F (fun i => -Q.jet (v i)) = _
    have hh := cubeScale F (-1) (fun i => Q.jet (v i))
    simpa only [neg_one_smul, show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_mul, hQv] using hh
  have hFv : 2 * F v =
      F ![v 0 - u 0, v 1, v 2] + F ![u 0, v 1 - u 1, v 2] +
        F ![u 0, u 1, v 2 - u 2] := by
    have hh := telescope F v u
    rw [hFu] at hh
    linear_combination hh
  have hT₀ : ‖F ![v 0 - u 0, v 1, v 2]‖ ≤ P := by
    convert hNorm _ _ _ (hdiff 0) (hv 1) (hv 2) using 1
    dsimp [P]
    ring
  have hT₁ : ‖F ![u 0, v 1 - u 1, v 2]‖ ≤ P := by
    convert hNorm _ _ _ (hu 0) (hdiff 1) (hv 2) using 1
    dsimp [P]
    ring
  have hT₂ : ‖F ![u 0, u 1, v 2 - u 2]‖ ≤ P := by
    convert hNorm _ _ _ (hu 0) (hu 1) (hdiff 2) using 1
    dsimp [P]
    ring
  have hV : ‖F v‖ ≤ 3 * P := by
    have ht := norm_add_le_of_le (norm_add_le_of_le hT₀ hT₁) hT₂
    rw [← hFv, norm_mul] at ht
    norm_num at ht
    linarith only [ht, norm_nonneg (F v)]
  have hD₀ : ‖F ![v 0, d 1, d 2]‖ ≤ P := by
    convert hNorm _ _ _ (hv 0) (hd 1) (hd 2) using 1
    dsimp [P]
    ring
  have hD₁ : ‖F ![d 0, v 1, d 2]‖ ≤ P := by
    convert hNorm _ _ _ (hd 0) (hv 1) (hd 2) using 1
    dsimp [P]
    ring
  have hD₂ : ‖F ![d 0, d 1, v 2]‖ ≤ P := by
    convert hNorm _ _ _ (hd 0) (hd 1) (hv 2) using 1
    dsimp [P]
    ring
  have hz := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le hV hD₀) hD₁) hD₂
  rw [← hFz, norm_mul] at hz
  norm_num at hz
  change ‖F z‖ ≤ P
  linarith only [hz, hP]

end QG.Scalar.Scattering
