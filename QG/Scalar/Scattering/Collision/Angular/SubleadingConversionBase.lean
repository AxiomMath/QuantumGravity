import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialTransfer
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornScreens

/-! Common-plane two-tensor to two-scalar modes and transfer of their exact polynomial certificate. -/

namespace QG.Scalar.Scattering.SubleadingConversionJet
open ScalarModel MixedRestBornPolynomial RecoilArithmetic
open MixedRestBornJet (Slots slots slots_toFinset diameter denominator momentum weight momenta sign)

open private diameter_pos denominator_pos lowered_momenta internal_denominator
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornJet
open private map_denominator map_momentum map_weight
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornPolynomialTransfer

private def tensorMode {K : Type} [CommRing K] (p : Bool) : JetMode K :=
  let x : Index → K := ![0, 1, 0, 0]
  let y : Index → K := ![0, 0, 1, 0]
  (Matrix.of fun i j =>
    if p then x i * x j - y i * y j else x i * y j + y i * x j, 0)

/-- The first two labels are unnormalized tensors in the same screen
orientation. The last two labels are scalar. -/
def rawMode {K : Type} [CommRing K] (p q : Bool) : Slots → JetMode K :=
  ![tensorMode p, tensorMode q, (0, 1), (0, 1)]

def value {K : Type} [CommRing K] (r half : K) (p q : Bool) : K :=
  jetClearedTreeOn slots (denominator r) 1 2 half (-1)
    (fun A i => ∑ a ∈ A, momentum r a i) (weight r) (fun a => denominator r • rawMode p q a)

def target {K : Type} [CommRing K] (r : K) (p q : Bool) : K :=
  denominator r ^ 8 * (2 * r ^ 2 * sign p q)

def seed (p q : Bool) : Field := jetSeed (rawMode p q)

/-- This is the same first correction step as in the mixed Born coefficient,
with the conversion seed in the tensor and scalar entries. -/
theorem value_eq_reduced (p q : Bool) {u : Field}
    (h : u = reducedStep (seed p q) (jetEulerAt 1 2 half (-1) d (seed p q))) :
    value x half p q = den ^ 4 * jetLagrangianAt 1 2 half (-1) d u Finset.univ := by
  rw [value, jetClearedTreeOn_eq _ slots_toFinset]
  let U := seed p q
  have h0 : jetClearedPartialTree den 1 2 half (-1) d (weight x)
      (fun a => den • rawMode p q a) 0 = scaleJetByCard den U :=
    funext (jetSeed_grade den (rawMode p q))
  have h1 : jetClearedPartialTree den 1 2 half (-1) d (weight x)
      (fun a => den • rawMode p q a) 1 = scaleJetByCard den u := by
    funext A
    change den ^ A.card • (jetClearedPartialTree den 1 2 half (-1) d (weight x)
        (fun a => den • rawMode p q a) 0 A) +
      (if A.card = 0 + 2 then jetDeDonder half (den ^ (A.card - 1) * weight x A)
        (jetEulerAt 1 2 half (-1) d
          (jetClearedPartialTree den 1 2 half (-1) d (weight x)
            (fun a => den • rawMode p q a) 0) A) else 0) = _
    rw [h0, jetEulerAt_grade, h]
    simp only [reducedStep, scaleJetByCard, smul_add]
    have hseed : den ^ A.card • U A = den • U A := by
      unfold U seed jetSeed
      simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : A = {a}
      · simp [ha]
      · simp [ha]
    rw [congrArg (fun m : JetMode C => den ^ A.card • m) hseed]
    congr 1
    split
    · rename_i hA
      simp only [hA, Nat.reduceSubDiff, jetDeDonder_smul]
      rw [show 0 + 1 = (1 : ℕ) by decide, pow_one]
    · simp
  change jetLagrangianAt 1 2 half (-1) d
    (jetClearedPartialTree den 1 2 half (-1) d (weight x)
      (fun a => den • rawMode p q a) 1) Finset.univ = _
  rw [h1, jetLagrangianAt_grade]
  rfl

private theorem map_rawMode {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (p q : Bool) (a : Slots) :
    jetModeMap f (rawMode p q a) = rawMode p q a := by
  fin_cases a
  all_goals
    apply Prod.ext
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jetModeMap, rawMode, tensorMode, apply_ite f]
    · simp [jetModeMap, rawMode, tensorMode]

private theorem map_value {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r h : K) (p q : Bool) :
    f (value r h p q) = value (f r) (f h) p q := by
  simp only [value, jetClearedTreeOn_eq _ slots_toFinset, map_jetClearedTree,
    map_denominator, map_one, map_ofNat, map_neg, map_sum, map_momentum, map_weight,
    map_jetMode_smul, map_rawMode]

private theorem map_target {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (r : K) (p q : Bool) :
    f (target r p q) = target (f r) p q := by
  cases p <;> cases q <;> simp [target, sign, map_denominator, map_ofNat]

theorem real_value_of_dense (p q : Bool) (h : value x half p q = target x p q) (r : ℝ) :
    value r (1/2) p q = target r p q := by
  let f := DensePoly.evalHom (Rat.castHom ℝ) r
  have hx : f x = r := by simp [f, x, DensePoly.eval_eq_eval₂]
  have hh : f half = 1/2 := by simp [f, half, DensePoly.eval_eq_eval₂]
  simpa only [map_value, map_target, hx, hh] using congrArg f h

noncomputable section

theorem value_eq_tree {r : ℝ} (hr : 0 < r) (p q : Bool) :
    ((value r (1/2) p q : ℝ) : ℂ) =
      denominator r ^ 8 • tree unitVertexConstants (momenta r)
        (fun a => jetModeMap Complex.ofRealHom (rawMode p q a)) := by
  have hd : (fun (A : Finset Slots) i => ∑ a ∈ A, momentum r a i) =
      fun A i => minkowski (∑ a ∈ A, momenta r a) (unit4 i) := by
    funext A i
    rw [minkowski_sum_left]
    simp only [lowered_momenta]
  have hclear := jetClearedTree_eq (denominator r) 1 2 (1/2) (-1)
    (fun A i => minkowski (∑ a ∈ A, momenta r a) (unit4 i)) (weight r)
    (fun A => (squareMass (momenta r) A)⁻¹) (rawMode p q) (internal_denominator hr)
  rw [value, jetClearedTreeOn_eq _ slots_toFinset, hd, hclear,
    tree_eq_realJetTree, Complex.real_smul, ← Complex.ofReal_mul]
  simp only [unitVertexConstants_vertex, one_pow, div_one, ← one_div, Slots, Fintype.card_fin]
  norm_num [← pow_mul]

private def modeScale (a : Slots) : ℝ :=
  if a = 0 ∨ a = 1 then Real.sqrt 2 else 1

/-- Divide the two tensor entries by their Frobenius norm. -/
def normalizedMode (p q : Bool) (a : Slots) : Mode :=
  (modeScale a)⁻¹ • jetModeMap Complex.ofRealHom (rawMode p q a)

private theorem normalized_tensor (p : Bool) :
    (Real.sqrt 2)⁻¹ • jetModeMap Complex.ofRealHom (tensorMode (K := ℝ) p) =
      mixedRestSpinMode p (axis 0) (axis 1) := by
  have h0 (i : Axis) : (![0, 1, 0, 0] : Index → ℝ) i.succ = axis 0 i := by
    fin_cases i <;> simp [axis]
  have h1 (i : Axis) : (![0, 0, 1, 0] : Index → ℝ) i.succ = axis 1 i := by
    fin_cases i <;> simp [axis]
  apply Prod.ext
  · ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    all_goals
      cases p <;>
        norm_num [tensorMode, jetModeMap, mixedRestSpinMode, mixedRestSpinMatrix, spatialPolarization,
          h0, h1, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_div, div_eq_mul_inv,
          mul_comm]
    all_goals push_cast; ring
  · simp [tensorMode, jetModeMap, mixedRestSpinMode, spatialPolarization]

theorem normalizedMode_eq (p q : Bool) :
    normalizedMode p q =
      ![mixedRestSpinMode p (axis 0) (axis 1), mixedRestSpinMode q (axis 0) (axis 1),
        scalarMode, scalarMode] := by
  funext a
  fin_cases a
  · exact normalized_tensor p
  · exact normalized_tensor q
  · simp [normalizedMode, modeScale, rawMode, jetModeMap, scalarMode]
  · simp [normalizedMode, modeScale, rawMode, jetModeMap, scalarMode]

theorem raw_tree_of_value {r : ℝ} (hr : 0 < r) (p q : Bool)
    (h : value r (1/2) p q = target r p q) :
    tree unitVertexConstants (momenta r) (fun a => jetModeMap Complex.ofRealHom (rawMode p q a)) =
      ((2 * r ^ 2 * sign p q : ℝ) : ℂ) := by
  apply (smul_right_inj (pow_ne_zero 8 (denominator_pos hr).ne')).mp
  rw [← value_eq_tree hr, h, Complex.real_smul, ← Complex.ofReal_mul]
  rfl

theorem unit_mass_coefficient_of_value (c : Constants) {r : ℝ} (hr : 0 < r)
    (p q : Bool) (h : value r (1/2) p q = target r p q) :
    tree c ((2 * diameter r)⁻¹ • momenta r) (normalizedMode p q) =
      ((c.vertex ^ 2 * (r ^ 2 / diameter r ^ 2) * sign p q / 4 : ℝ) : ℂ) := by
  have hD := (diameter_pos r).ne'
  obtain ⟨L, hL⟩ := tree_multilinear unitVertexConstants (momenta r)
  have hnorm : tree unitVertexConstants (momenta r) (normalizedMode p q) =
      ((∏ a : Slots, (modeScale a)⁻¹) : ℝ) • tree unitVertexConstants (momenta r)
        (fun a => jetModeMap Complex.ofRealHom (rawMode p q a)) := by
    simp only [hL]
    unfold normalizedMode
    exact L.map_smul_univ _ _
  have hprod : (∏ a : Slots, (modeScale a)⁻¹) = (2 : ℝ)⁻¹ := by
    norm_num [Slots, Fin.prod_univ_succ, modeScale]
  rw [tree_unit_vertex _ _ _ (by simp [Slots]), tree_dilate_nonzero _ _
    (inv_ne_zero (mul_ne_zero (by norm_num) hD)), hnorm, raw_tree_of_value hr p q h, hprod]
  simp only [Slots, Fintype.card_fin, show 4 - 2 = 2 by decide, Complex.real_smul,
    ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

end
end QG.Scalar.Scattering.SubleadingConversionJet
