import QG.Scalar.Geometry.Radial.Evolution.RadialConformalRay
import QG.Scalar.Geometry.Radial.Evolution.RadialUniqueness
import QG.Scalar.Geometry.Dirichlet.PerturbHolder

/-! Test the radial momentum constraint with physical homogeneous Dirichlet fields. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical
open QG.ScalarModel.BH (units)

private theorem radialLongitudinal_pair {A : Mat3} {Z : Vector3} (hA : A.IsSymm)
    (htr : A.trace = 0) (x : Space3) :
    dot3 A (radialLongitudinal Z x) = 2 * ∑ i, ∑ j, partialD (Z i) j x * A i j := by
  let D (i j : Axis) := partialD (Z i) j x
  have hswap : (∑ i, ∑ j, A i j * D j i) = ∑ i, ∑ j, A i j * D i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hA.apply j i]
  have hδ (i j : Axis) : A i j * (2 / 3 * kr i j * ∑ k, D k k) =
      if i = j then A i i * (2 / 3 * ∑ k, D k k) else 0 := by
    by_cases hij : i = j <;> simp [kr, hij]
  have hzero : (∑ i, ∑ j, A i j * (2 / 3 * kr i j * ∑ k, D k k)) = 0 := by
    simp only [hδ, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul,
      show ∑ i, A i i = 0 from htr, zero_mul]
  change (∑ i, ∑ j, A i j * (D i j + D j i - 2 / 3 * kr i j * ∑ k, D k k)) = _
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hzero, sub_zero,
    hswap, two_mul]
  simp only [D, mul_comm (A _ _) (partialD _ _ _)]

private theorem radial_longitudinal_source_pair {A : Metric3} {Z S : Vector3}
    (hAs : MatSmooth 1 A) (hAm : ∀ i j : Axis, MemLp (fun x => A x i j) 2 volume)
    (hSym : ∀ x, (A x).IsSymm) (hTr : ∀ x, (A x).trace = 0)
    (hZs : ∀ i : Axis, ContDiff ℝ 1 (Z i)) (hZm : ∀ i : Axis, MemLp (Z i) 6 volume)
    (hG : ∀ i j : Axis, MemLp (partialD (Z i) j) 2 volume)
    (hS : ∀ i : Axis, MemLp (S i) (6/5) volume)
    (hdiv : ∀ i x, divergence (fun j z => A z i j) x = S i x) :
    ∫ x, dot3 (A x) (radialLongitudinal Z x) = -2 * ∑ i, ∫ x, Z i x * S i x := by
  let W (i : Axis) : Vector3 := fun j x => Z i x * A x i j
  let D (i j : Axis) (x : Space3) := partialD (Z i) j x * A x i j
  let H (i : Axis) (x : Space3) := Z i x * S i x
  let : ENNReal.HolderTriple 6 (6/5) 1 := by
    have h : Real.HolderTriple 6 (6/5) 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos] using h.ennrealOfReal
  have hH (i : Axis) : Integrable (H i) := (hZm i).integrable_mul (hS i)
  have hD (i j : Axis) : Integrable (D i j) := (hG i j).integrable_mul (hAm i j)
  have hJ (i : Axis) : Integrable (fun x => ∑ j, D i j x) :=
    integrable_finsetSum _ fun j _ => hD i j
  have hDerivative (i : Axis) (x : Space3) :
      divergence (W i) x = (∑ j, D i j x) + H i x := by
    have hline (j : Axis) : partialD (W i j) j x =
        D i j x + Z i x * partialD (fun z => A z i j) j x := by
      rw [add_comm]
      simpa only [D, W, mul_comm (A x i j) (partialD (Z i) j x)] using
        partialD_mul ((hZs i).differentiable one_ne_zero x)
          ((hAs i j).differentiable one_ne_zero x) j
    change (∑ j, partialD (W i j) j x) = _
    simp only [hline, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ j, partialD (fun z => A z i j) j x) = S i x from hdiv i x]
  have hz (i : Axis) : (∫ x, ∑ j, D i j x) = -(∫ x, H i x) := by
    have hi : Integrable (divergence (W i)) := ((hJ i).add (hH i)).congr
      (.of_forall fun x => (hDerivative i x).symm)
    have hCur : Current (W i) := fun j => (hZs i).mul (hAs i j)
    have h := Energy.divergence_zero_mul_memLp (hZm i) (hAm i) hCur hi
    change (∫ x, divergence (W i) x) = 0 at h
    simp_rw [hDerivative] at h
    rw [integral_add (hJ i) (hH i)] at h
    exact eq_neg_of_add_eq_zero_left h
  simp_rw [radialLongitudinal_pair (hSym _) (hTr _)]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hJ i)]
  simp_rw [hz, Finset.sum_neg_distrib]
  change 2 * -(∑ i, ∫ x, Z i x * S i x) = _
  ring

private theorem radial_weighted_momentum_data {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : Canonical.BH.FractionSymbol.regularSolve q a ψ)
    (hc : ScalarOnly (toEnergy units q)) :
    let u (x : Space3) := ψ ‖x‖
    let P (x : Space3) := u x ^ 4 • radialLongitudinal a.1.2 x
    MatSmooth 1 P ∧ (∀ i j, MemLp (fun x => P x i j) 2 volume) ∧
      (∀ i x, divergence (fun j z => P z i j) x =
        velocity (toEnergy units q) sc x *
          partialD (position (toEnergy units q) sc) i x / 2) := by
  intro u P
  let y := toEnergy units q
  have he (x : Space3) : a.1.1 x = u x ^ 4 - 1 := (hs.2.2.1 x).2.1
  have hp (x : Space3) : 0 ≤ u x := (hs.2.2.1 x).1.le
  have hend := hs.2.2.2.2.2.1
  obtain ⟨hm,_,_,_,_,hA⟩ := Energy.radial_fields hs.2.1 hc he hp hend
  have hM : spatialMomentum units y a = radialLongitudinal a.1.2 :=
    scalar_momentum_longitudinal units hc a
  have hEq (i j : Axis) : momentumVector ((Energy.data y).metric units (Energy.potentials a))
      ((Energy.data y).momentum units (Energy.potentials a)) i j = fun x => P x i j := by
    rw [Energy.metric_data, Energy.momentum_data, hm, hM]
    funext x
    change ((Energy.conformalMetric u x) * radialLongitudinal a.1.2 x) i j = _
    rw [Energy.conformalMetric, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨fun i j => hEq i j ▸ (hA i).1 j, fun i j => hEq i j ▸ (hA i).2 j, fun i x => ?_⟩
  have h := (hs.2.2.1 x).2.2.2.1 i
  change (∑ j, partialD (fun z => (u z ^ 4 • spatialMomentum units y a z) i j) j x) = _ at h
  rw [hM] at h
  exact h

/-- The difference of two physical scalar momentum constraints can be
tested by the difference of their longitudinal potentials. The exact
identity uses the positive conformal coefficient of the later solve
and a single coefficient difference against the original momentum. -/
theorem regularSolve_radial_momentum_difference_pair
    {q₀ q₁ : Amp} {a₀ a₁ : Aux} {ψ₀ ψ₁ : ℝ → ℝ}
    (hs₀ : Canonical.BH.FractionSymbol.regularSolve q₀ a₀ ψ₀)
    (hs₁ : Canonical.BH.FractionSymbol.regularSolve q₁ a₁ ψ₁)
    (hsc₀ : ScalarOnly (toEnergy ScalarModel.BH.units q₀))
    (hsc₁ : ScalarOnly (toEnergy ScalarModel.BH.units q₁))
    (hsource : ∀ i : Axis, MemLp (fun x =>
      velocity (toEnergy ScalarModel.BH.units q₁) sc x *
          partialD (position (toEnergy ScalarModel.BH.units q₁) sc) i x / 2 -
        velocity (toEnergy ScalarModel.BH.units q₀) sc x *
          partialD (position (toEnergy ScalarModel.BH.units q₀) sc) i x / 2) (6/5) volume) :
    let Z := a₁.1.2 - a₀.1.2
    let A (x : Space3) := ψ₁ ‖x‖ ^ 4 • radialLongitudinal a₁.1.2 x -
      ψ₀ ‖x‖ ^ 4 • radialLongitudinal a₀.1.2 x
    ∫ x, dot3 (A x) (radialLongitudinal Z x) =
      -2 * ∑ i, ∫ x, Z i x *
        (velocity (toEnergy ScalarModel.BH.units q₁) sc x *
          partialD (position (toEnergy ScalarModel.BH.units q₁) sc) i x / 2 -
         velocity (toEnergy ScalarModel.BH.units q₀) sc x *
          partialD (position (toEnergy ScalarModel.BH.units q₀) sc) i x / 2) := by
  intro Z A
  let u₀ (x : Space3) := ψ₀ ‖x‖
  let u₁ (x : Space3) := ψ₁ ‖x‖
  obtain ⟨hAs₀, hAm₀, hd₀⟩ := radial_weighted_momentum_data hs₀ hsc₀
  obtain ⟨hAs₁, hAm₁, hd₁⟩ := radial_weighted_momentum_data hs₁ hsc₁
  have hZ {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
      (hs : Canonical.BH.FractionSymbol.regularSolve q a ψ) (i : Axis) :
      (∀ n : ℕ, ContDiff ℝ n (a.1.2 i)) ∧ MemLp (a.1.2 i) 6 volume ∧
        ∀ j : Axis, MemLp (partialD (a.1.2 i) j) 2 volume := by
    have hi : a.1.2 i ∈ auxFields a := auxiliarySlot_mem a (false, some i)
    exact ⟨(hs.2.1.regular _ hi).1, hs.2.1.dirichlet _ hi, (hs.2.1.regular _ hi).2.2⟩
  have hZd (i : Axis) := ((hZ hs₁ i).1 1).differentiable one_ne_zero
  have hZ₀d (i : Axis) := ((hZ hs₀ i).1 1).differentiable one_ne_zero
  apply radial_longitudinal_source_pair
    (fun i j => (hAs₁ i j).sub (hAs₀ i j)) (fun i j => (hAm₁ i j).sub (hAm₀ i j))
  · intro x
    have h₁ := (radialLongitudinal_symm a₁.1.2 x).smul (u₁ x ^ 4)
    have h₀ := (radialLongitudinal_symm a₀.1.2 x).smul (u₀ x ^ 4)
    exact h₁.sub h₀
  · intro x
    change Matrix.trace ((u₁ x ^ 4 • radialLongitudinal a₁.1.2 x) -
      (u₀ x ^ 4 • radialLongitudinal a₀.1.2 x)) = 0
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      radialLongitudinal_trace, radialLongitudinal_trace, smul_zero, smul_zero, sub_zero]
  · exact fun i => ((hZ hs₁ i).1 1).sub ((hZ hs₀ i).1 1)
  · exact fun i => (hZ hs₁ i).2.1.sub (hZ hs₀ i).2.1
  · intro i j
    have he : partialD (Z i) j = partialD (a₁.1.2 i) j - partialD (a₀.1.2 i) j := by
      funext x
      simp only [Z, Pi.sub_apply, partialD, fderiv_sub (hZd i x) (hZ₀d i x), sub_apply]
    rw [he]
    exact ((hZ hs₁ i).2.2 j).sub ((hZ hs₀ i).2.2 j)
  · exact hsource
  · intro i x
    have hdiff (j : Axis) : partialD (fun z => A z i j) j x =
        partialD (fun z => (u₁ z ^ 4 • radialLongitudinal a₁.1.2 z) i j) j x -
        partialD (fun z => (u₀ z ^ 4 • radialLongitudinal a₀.1.2 z) i j) j x := by
      let T₁ (z : Space3) := (u₁ z ^ 4 • radialLongitudinal a₁.1.2 z) i j
      let T₀ (z : Space3) := (u₀ z ^ 4 • radialLongitudinal a₀.1.2 z) i j
      change fderiv ℝ (T₁ - T₀) x (axis j) =
        fderiv ℝ T₁ x (axis j) - fderiv ℝ T₀ x (axis j)
      have h₁ : DifferentiableAt ℝ T₁ x := (hAs₁ i j).differentiable one_ne_zero x
      have h₀ : DifferentiableAt ℝ T₀ x := (hAs₀ i j).differentiable one_ne_zero x
      rw [fderiv_sub h₁ h₀, sub_apply]
    change (∑ j, partialD (fun z => A z i j) j x) = _
    simp_rw [hdiff, Finset.sum_sub_distrib]
    change divergence (fun j z => (u₁ z ^ 4 • radialLongitudinal a₁.1.2 z) i j) x -
      divergence (fun j z => (u₀ z ^ 4 • radialLongitudinal a₀.1.2 z) i j) x = _
    rw [hd₁ i x, hd₀ i x]

end QG.Scalar.Geometry
