import QG.Scalar.Geometry.MassVariation.MassRayPositiveVacuumProfile
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Reduction of the semidefinite translated vacuum profile to the scalar rigidity step. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff ENNReal Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Canonical

theorem partialD_zero_of_nonnegative_zero {h : Function3} (hn : ∀ x, 0 ≤ h x)
    {x : Space3} (hx : h x = 0) (i : Axis) : partialD h i x = 0 := by
  have hm : IsMinOn h univ x := fun y _ => hx ▸ hn y
  have hd := (hm.isLocalMin (univ_mem : (univ : Set Space3) ∈ 𝓝 x)).fderiv_eq_zero
  simp [partialD, hd]

theorem weighted_momentum_extends_across_zero {h : Function3} {B : Space3 → Mat3}
    (hn : ∀ x, 0 ≤ h x) (hh : Differentiable ℝ h)
    (hB : ∀ i j, Differentiable ℝ (fun z => B z i j))
    (hdiv : ∀ i x, 0 < h x →
      (∑ j, partialD (fun z => (h z • B z) i j) j x) = 0) :
    ∀ i x, (∑ j, partialD (fun z => (h z • B z) i j) j x) = 0 := by
  intro i x
  by_cases hx : 0 < h x
  · exact hdiv i x hx
  · have hz : h x = 0 := le_antisymm (le_of_not_gt hx) (hn x)
    apply Finset.sum_eq_zero
    intro j _
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [partialD_mul (hh x) (hB i j x), hz,
      partialD_zero_of_nonnegative_zero hn hz j, zero_mul, mul_zero, add_zero]

namespace Dirichlet

open private native_six_longitudinal_eq_zero from QG.Scalar.Geometry.MassVariation.MassRayPositiveVacuumProfile

theorem orderSix_value_contDiff_four (u : ScalarCompletion 6) :
    ContDiff ℝ 4 (⇑(dirichletValue 4 u)) := by
  have h := dirichletValue_contDiffOn_time_space 4 (I := univ) isOpen_univ (s := 4)
    (by decide) (f := fun _ => u) contDiffOn_const
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 4 (fun x : Space3 => ((0 : ℝ), x)))

/-- Propagate the vacuum equations from the open positive-metric region
through any zeros of the metric, then apply scalar rigidity. -/
theorem nonnegative_vacuum_primal_profile_of_scalar_rigidity
    (V : AuxiliarySlot → ScalarCompletion 6)
    (hScalar : ∀ h : Function3, ContDiff ℝ 4 h → (∀ x, 0 ≤ h x) →
      Tendsto h (Bornology.cobounded Space3) (𝓝 1) →
      (∀ i, MemLp (partialD h i) 2 volume) →
      (∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0) →
      h = 1)
    (hNonneg : ∀ x, 0 ≤ 1 + dirichletValue 4 (V (false,none)) x)
    (hMomentum : ∀ (i : Axis) (x : Space3),
      let h (z : Space3) := 1 + dirichletValue 4 (V (false,none)) z
      let Y : Vector3 := fun j => dirichletValue 4 (V (false,some j))
      0 < h x → (∑ j, partialD (fun z => (h z • radialLongitudinal Y z) i j) j x) = 0)
    (hLapse : ∀ x : Space3,
      let h (z : Space3) := 1 + dirichletValue 4 (V (false,none)) z
      let Y : Vector3 := fun j => dirichletValue 4 (V (false,some j))
      let A := h x • radialLongitudinal Y x
      0 < h x →
        3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 512 * Real.pi^2 * dot3 A A) :
    ∀ (k : Option Axis), dirichletValue 4 (V (false,k)) = 0 := by
  let H : Function3 := dirichletValue 4 (V (false,none))
  let h : Function3 := fun z => 1 + H z
  let Y : Vector3 := fun j => dirichletValue 4 (V (false,some j))
  have hAux (q : AuxiliarySlot) := nativeAuxiliaryIncrement_dirichlet V q
  simp only [nativeAuxiliaryIncrement_slot] at hAux
  have hh : ContDiff ℝ 4 h := contDiff_const.add (orderSix_value_contDiff_four _)
  have hY (j : Axis) : ContDiff ℝ 2 (Y j) := (hAux (false,some j)).1
  have hY₆ (j : Axis) : MemLp (Y j) 6 volume := (hAux (false,some j)).2.2.2
  have hD (i j : Axis) : MemLp (partialD (Y i) j) 2 volume := (hAux (false,some i)).2.2.1 j
  have hLs (i j : Axis) : ContDiff ℝ 1 (fun x => radialLongitudinal Y x i j) := by
    simp only [radialLongitudinal, Matrix.of_apply]
    exact ((partialD_smooth (hY i) j).add (partialD_smooth (hY j) i)).sub
      (contDiff_const.mul (ContDiff.sum fun k _ => partialD_smooth (hY k) k))
  have hAs (i j : Axis) : ContDiff ℝ 1 (fun x => (h x • radialLongitudinal Y x) i j) := by
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      (hh.of_le (by decide : (1 : ℕ∞ω) ≤ 4)).mul (hLs i j)
  have hTop : MemLp h ⊤ volume := by
    refine memLp_top_of_bound hh.continuous.aestronglyMeasurable
      (1 + ‖dirichletValue 4 (V (false,none))‖) (.of_forall fun x => ?_)
    calc
      ‖h x‖ ≤ ‖(1 : ℝ)‖ + ‖H x‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_one]
        exact add_le_add_right ((dirichletValue 4 (V (false,none))).norm_coe_le_norm x) 1
  have hA₂ (i j : Axis) : MemLp (fun x => (h x • radialLongitudinal Y x) i j) 2 volume := by
    simp only [Matrix.smul_apply, smul_eq_mul, radialLongitudinal, Matrix.of_apply]
    have hterm := ((hD i j).add (hD j i)).sub
      ((memLp_finsetSum' Finset.univ fun k _ => hD k k).const_mul (2 / 3 * kr i j))
    exact hTop.mul hterm
  have hDiv := weighted_momentum_extends_across_zero hNonneg (hh.differentiable (by decide))
    (fun i j => (hLs i j).differentiable one_ne_zero) hMomentum
  have hA := weighted_longitudinal_zero_of_divergence_zero hNonneg
    (fun i => ⟨(hY i).of_le (by decide), hY₆ i⟩) hD hAs hA₂ hDiv
  change ∀ x, h x • radialLongitudinal Y x = 0 at hA
  have hEnd : Tendsto h (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hAux (false,none)).2.1
  have hGrad (i : Axis) : MemLp (partialD h i) 2 volume := by
    have he : partialD h i = partialD H i := by
      funext z
      simp [h, partialD, fderiv_const_add]
    rw [he]
    exact (hAux (false,none)).2.2.1 i
  have hEq (x : Space3) : 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0 := by
    by_cases hx : 0 < h x
    · have he := hLapse x hx
      change 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x =
        512 * Real.pi^2 * dot3 (h x • radialLongitudinal Y x) (h x • radialLongitudinal Y x) at he
      rw [hA x, show dot3 (0 : Mat3) 0 = 0 by simp [dot3], mul_zero] at he
      exact he
    · have hz : h x = 0 := le_antisymm (le_of_not_gt hx) (hNonneg x)
      have hd (i : Axis) : partialD h i x = 0 :=
        partialD_zero_of_nonnegative_zero (h := h) hNonneg hz i
      simp [hz, hd]
  have hOne : h = 1 := hScalar h hh hNonneg hEnd hGrad hEq
  have hL (x : Space3) : radialLongitudinal Y x = 0 := by
    have hx : h x = 1 := congrFun hOne x
    simpa only [hx, one_smul] using hA x
  have hZeroY := native_six_longitudinal_eq_zero (fun j => V (false,some j)) hD hL
  intro k
  apply BoundedContinuousFunction.ext
  intro x
  cases k with
  | none =>
    have he : (1 : ℝ) + H x = 1 := congrFun hOne x
    change H x = 0
    linarith
  | some j => exact hZeroY j x

end Dirichlet
end QG.Scalar.Geometry
