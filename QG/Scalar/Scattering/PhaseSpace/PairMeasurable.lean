import QG.Scalar.Scattering.Trees.Vertices.TreeMeasurable
import QG.Scalar.Scattering.PhaseSpace.Rest
import QG.Scalar.Scattering.Collision.Angular.Edge
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem measurable_comp_nonneg {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    {g : ℝ → ℝ} (hf : Measurable f) (hg : ContinuousOn g (Set.Ioi 0))
    (hn : ∀ x, 0 ≤ f x) : Measurable (fun x => g (f x)) := by
  let g₀ := (Set.Ioi (0 : ℝ)).piecewise g (fun _ => g 0)
  have hg₀ : Measurable g₀ :=
    hg.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
  have hcomp : (fun x => g (f x)) = g₀ ∘ f := by
    funext x
    by_cases hx : 0 < f x
    · simp [g₀, hx]
    · change g (f x) = g₀ (f x)
      simp [g₀, le_antisymm (le_of_not_gt hx) (hn x)]
  rw [hcomp]
  exact hg₀.comp hf

theorem norm_unitDirection_le_one (p : Space3) : ‖unitDirection p‖ ≤ 1 := by
  by_cases hp : p = 0
  · simp [unitDirection, hp]
  · rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]

private theorem abs_pairCos_le_one (p q : Shell 2) (i j : Spins 2) :
    |pairCos p q i j| ≤ 1 := by
  unfold pairCos
  dsimp only
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa only [one_mul] using
    mul_le_mul (norm_unitDirection_le_one _) (norm_unitDirection_le_one _) (norm_nonneg _) zero_le_one

theorem measurable_pairCos (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => pairCos z.1 z.2 i j) := by
  unfold pairCos unitDirection rest boostTo total nullVec invariantMass minkowski
  dsimp only
  fun_prop

private theorem measurable_loopInput (μ C : ℝ) :
    Measurable (fun z : ℝ × ℝ => loopInput z.1 z.2 μ C) := by
  let a (z : ℝ × ℝ) : Fin 3 → ℝ := ![z.1, -z.1 * z.2, -z.1 * (1 - z.2)]
  let L (z : ℝ × ℝ) (i : Fin 3) : ℂ :=
    (Real.log (|a z i| / μ ^ 2) : ℂ) - if 0 < a z i then Complex.I * Real.pi else 0
  let A (z : ℝ × ℝ) (i j : Fin 3) := (a z i ^ 4 + a z j ^ 4) / (8 * a z i * a z j)
  let B (z : ℝ × ℝ) (i : Fin 3) :=
    (163 * (a z (i + 1) ^ 2 + a z (i + 2) ^ 2) + 43 * a z (i + 1) * a z (i + 2)) / 960
  have ha (i : Fin 3) : Measurable (fun z => a z i) := by
    fin_cases i <;> simp [a] <;> fun_prop
  have hL (i : Fin 3) : Measurable (fun z => L z i) := by
    dsimp only [L]
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp ((ha i).abs.div_const (μ ^ 2)))).sub
        (Measurable.ite (measurableSet_lt measurable_const (ha i)) measurable_const measurable_const)
  have hA (i j : Fin 3) : Measurable (fun z => A z i j) := by
    dsimp only [A]
    fun_prop
  have hB (i : Fin 3) : Measurable (fun z => B z i) := by
    dsimp only [B]
    fun_prop
  have hsum : Measurable (fun z => ∑ i : Fin 3, ∑ j : Fin 3,
      if i < j then (A z i j : ℂ) * (L z i - L z j) ^ 2 else 0) := by
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact (Complex.continuous_ofReal.measurable.comp (hA i j)).mul
        (((hL i).sub (hL j)).pow_const 2)
    · simp only [hij, ite_false]
      exact measurable_const
  have hsumB : Measurable (fun z => ∑ i : Fin 3, (B z i : ℂ) * L z i) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (Complex.continuous_ofReal.measurable.comp (hB i)).mul (hL i)
  have hquad : Measurable (fun z => ∑ i : Fin 3, a z i ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ => (ha i).pow_const 2
  change Measurable (fun z =>
    (-16 : ℂ) * (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (A z i j : ℂ) *
      (L z i - L z j) ^ 2 else 0) -
    32 * (∑ i : Fin 3, (B z i : ℂ) * L z i) + C * (∑ i : Fin 3, a z i ^ 2 : ℝ))
  exact ((measurable_const.mul hsum).sub (measurable_const.mul hsumB)).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hquad))

private def pairFormula (A : CollisionData) (full : Bool) (i j : Spins 2)
    (ξ b L : ℝ) (M : ℂ) : ℂ := by
  classical
  let r := (1 - b) / 2
  let d := r * (1 - r)
  let w := ξ * Real.sqrt (1 - d)
  let v := d / (1 - d) ^ (3 / 2 : ℝ)
  let x := 4 * w / v
  let y := hStar * w
  let α := A.zeta (w / A.edge)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  let δ := if full ∧ mixedPair i ∧ mixedPair j then A.adjust ξ * A.bump b else 0
  exact if allScalar i ∧ allScalar j then
    ↑(α * (Real.pi * x * Q + Q ^ 2 * L) +
      (1 - α) * Real.pi * A.u x : ℝ)
    else M / 2 * (α * Q * (A.u y / y) + (1 - α) * (A.u x / x) + δ : ℝ)

private theorem pair_r_nonneg (b : ℝ) (hb : |b| ≤ 1) : 0 ≤ (1 - b) / 2 := by
  linarith [(abs_le.mp hb).2]

private theorem pair_one_sub_r_nonneg (b : ℝ) (hb : |b| ≤ 1) : 0 ≤ 1 - (1 - b) / 2 := by
  linarith [(abs_le.mp hb).1]

private theorem pair_one_sub_d_nonneg (r : ℝ) : 0 ≤ 1 - r * (1 - r) := by
  nlinarith [sq_nonneg (r - 1 / 2)]

private theorem measurable_pair_scalar_weight {X : Type*} [MeasurableSpace X]
    {α x Q L u : X → ℝ} (mα : Measurable α) (mx : Measurable x) (mQ : Measurable Q)
    (mL : Measurable L) (mu : Measurable u) :
    Measurable (fun z => (↑(α z * (Real.pi * x z * Q z + Q z ^ 2 * L z) +
      (1 - α z) * Real.pi * u z : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    ((mα.mul (((measurable_const.mul mx).mul mQ).add ((mQ.pow_const 2).mul mL))).add
      (((measurable_const.sub mα).mul measurable_const).mul mu))

private theorem measurable_pair_tensor_weight {X : Type*} [MeasurableSpace X]
    {α Q x y uX uY δ : X → ℝ} {M : X → ℂ} (mα : Measurable α) (mQ : Measurable Q)
    (mx : Measurable x) (my : Measurable y) (muX : Measurable uX) (muY : Measurable uY)
    (mδ : Measurable δ) (hm : Measurable M) :
    Measurable (fun z => M z / 2 * (α z * Q z * (uY z / y z) +
      (1 - α z) * (uX z / x z) + δ z : ℝ)) :=
  (hm.div_const 2).mul (Complex.continuous_ofReal.measurable.comp
    ((((mα.mul mQ).mul (muY.div my)).add ((measurable_const.sub mα).mul (muX.div mx))).add mδ))

private theorem measurable_pairFormula {X : Type*} [MeasurableSpace X]
    (A : CollisionData) (full : Bool) (i j : Spins 2) {ξ b L : X → ℝ} {M : X → ℂ}
    (mξ : Measurable ξ) (mb : Measurable b) (mL : Measurable L) (hm : Measurable M)
    (hξ : ∀ z, 0 ≤ ξ z) (hb : ∀ z, |b z| ≤ 1) :
    Measurable (fun z => pairFormula A full i j (ξ z) (b z) (L z) (M z)) := by
  classical
  let r (z : X) := (1 - b z) / 2
  let d (z : X) := r z * (1 - r z)
  let w (z : X) := ξ z * Real.sqrt (1 - d z)
  let v (z : X) := d z / (1 - d z) ^ (3 / 2 : ℝ)
  let x (z : X) := 4 * w z / v z
  let y (z : X) := hStar * w z
  let α (z : X) := A.zeta (w z / A.edge)
  let Q (z : X) := if w z ≤ A.edge then edgeQ A.χ (w z) (v z) else 0
  have mr : Measurable r := (measurable_const.sub mb).div_const 2
  have md : Measurable d := mr.mul (measurable_const.sub mr)
  have mw : Measurable w :=
    mξ.mul (Real.continuous_sqrt.measurable.comp (measurable_const.sub md))
  have mv : Measurable v :=
    md.div ((Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).measurable.comp
      (measurable_const.sub md))
  have mx : Measurable x := (measurable_const.mul mw).div mv
  have my : Measurable y := measurable_const.mul mw
  have mα : Measurable α :=
    measurable_const.sub ((A.smooth 0).continuous.measurable.comp
      (measurable_const.mul (mw.div_const A.edge)))
  have mQ : Measurable Q := Measurable.ite (measurableSet_le mw measurable_const)
    ((measurable_edgeQ A).comp (mw.prodMk mv)) measurable_const
  have hd (z) : 0 ≤ d z :=
    mul_nonneg (pair_r_nonneg (b z) (hb z)) (pair_one_sub_r_nonneg (b z) (hb z))
  have hd' (z) : 0 ≤ 1 - d z := pair_one_sub_d_nonneg (r z)
  have hw (z) : 0 ≤ w z := mul_nonneg (hξ z) (Real.sqrt_nonneg _)
  have hv (z) : 0 ≤ v z := div_nonneg (hd z) (Real.rpow_nonneg (hd' z) _)
  have hx (z) : 0 ≤ x z := div_nonneg (mul_nonneg (by norm_num) (hw z)) (hv z)
  have hy (z) : 0 ≤ y z := mul_nonneg (by unfold hStar; positivity) (hw z)
  have muX := measurable_comp_nonneg mx A.positive.2.2.2.1 hx
  have muY := measurable_comp_nonneg my A.positive.2.2.2.1 hy
  let δ (z : X) :=
    if full ∧ mixedPair i ∧ mixedPair j then A.adjust (ξ z) * A.bump (b z) else 0
  have mδ : Measurable δ :=
    ((measurable_comp_nonneg mξ (A.adjustment.1 0).2.continuousOn hξ).mul
      ((A.adjustment.1 0).1.continuous.measurable.comp mb)).fun_ite_const measurable_const
  let scalar (z : X) : ℂ :=
    ↑(α z * (Real.pi * x z * Q z + Q z ^ 2 * L z) +
      (1 - α z) * Real.pi * A.u (x z) : ℝ)
  let tensor (z : X) : ℂ :=
    M z / 2 *
      (α z * Q z * (A.u (y z) / y z) + (1 - α z) * (A.u (x z) / x z) + δ z : ℝ)
  have mscalar : Measurable scalar := measurable_pair_scalar_weight mα mx mQ mL muX
  have mtensor : Measurable tensor :=
    measurable_pair_tensor_weight mα mQ mx my muX muY mδ hm
  have hform : (fun z : X => pairFormula A full i j (ξ z) (b z) (L z) (M z)) =
      (fun z : X => if allScalar i ∧ allScalar j then scalar z else tensor z) := by
    simp only [pairFormula, scalar, tensor, δ, Q, α, y, x, v, w, d, r]
  rw [hform]
  exact Measurable.fun_ite_const (p := allScalar i ∧ allScalar j)
    (f := scalar) (g := tensor) mscalar mtensor

private def pairLoopValue (μ C ξ b : ℝ) : ℝ := (loopInput ξ ((1 - b) / 2) μ C).re

private theorem measurable_pairLoopValue (μ C : ℝ) :
    Measurable (fun z : ℝ × ℝ => pairLoopValue μ C z.1 z.2) := by
  let e (z : ℝ × ℝ) : ℝ × ℝ := (z.1, (1 - z.2) / 2)
  have he : Measurable e := measurable_fst.prodMk ((measurable_const.sub measurable_snd).div_const 2)
  let L (z : ℝ × ℝ) := loopInput z.1 z.2 μ C
  have hL : Measurable L := measurable_loopInput μ C
  have hEq : (fun z : ℝ × ℝ => pairLoopValue μ C z.1 z.2) = Complex.re ∘ L ∘ e := by
    funext z
    simp only [pairLoopValue, Function.comp_apply, L, e]
  rw [hEq]
  exact Complex.continuous_re.measurable.comp (hL.comp he)

private theorem pairKernel_eq_pairFormula (A : CollisionData) (c : Constants) (full : Bool)
    (p q : Shell 2) (i j : Spins 2) :
    pairKernel A c full p q i j =
      let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
      let b := pairCos p q i j
      pairFormula A full i j ξ b (pairLoopValue A.μ A.contact ξ b) (treeEntry c p q i j) := by
  simp only [pairKernel, pairFormula, pairLoopValue]

theorem measurable_pairKernel (A : CollisionData) (c : Constants) (full : Bool) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => pairKernel A c full z.1 z.2 i j) := by
  let ξ (z : Shell 2 × Shell 2) := c.G * invariantMass (total z.1) ^ 2 / c.hbar
  have mξ : Measurable ξ := by
    unfold ξ invariantMass minkowski total nullVec
    fun_prop
  have hξ (z) : 0 ≤ ξ z := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  have mb := measurable_pairCos i j
  have mL := (measurable_pairLoopValue A.μ A.contact).comp (mξ.prodMk mb)
  simp only [pairKernel_eq_pairFormula]
  exact measurable_pairFormula A full i j mξ mb mL (measurable_treeEntry c i j) hξ (fun z => abs_pairCos_le_one z.1 z.2 i j)

theorem measurable_orderedSG (c : Constants) (A : CollisionData) (i j : Hel) :
    Measurable (fun z : ℝ × Angle × Angle => orderedSG c A z.1 z.2.1 z.2.2 i j) := by
  let e (z : ℝ × Angle × Angle) :=
    (opposite (c.mass * Real.sqrt z.1) z.2.2.val, opposite (c.mass * Real.sqrt z.1) z.2.1.val)
  have he : Continuous e := by
    unfold e opposite
    fun_prop
  have hpair := measurable_pairKernel A c false ![sc, .inl j] ![sc, .inl i]
  change Measurable (fun z => (2 : ℂ) *
    pairKernel A c false (e z).1 (e z).2 ![sc, .inl j] ![sc, .inl i])
  exact measurable_const.mul (hpair.comp he.measurable)

end QG.Scalar.Scattering
