import QG.Scalar.Scattering.Delay.DelayCircleGenerator
import QG.Scalar.Scattering.Delay.DelayStrongExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Bounded exponential evolution of the exact canonical circle entry. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private delayWidthValid delayTotalUnsandwiched_tendsto delayFreeConjugate_smul from QG.Scalar.Scattering.Delay.DelayTotalGenerator

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

theorem delayCircleGenerator_skew (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) :
    delayCircleGenerator p A d ϑ n a ∈ skewAdjoint (Op x.H) := by
  let P := Pna x d n a
  let U := 1 - Lna x d n a
  let T := (delayPieceCarrier x d ϑ).op
  let K := delayPieceQuartic p A d n a
  let C := T * K + K * T
  have hP : star P = P := (delayPna_selfAdjoint x d n a).star_eq
  have hU : star U = U :=
    ((IsSelfAdjoint.one (Op x.H)).sub (delayLna_selfAdjoint x d n a)).star_eq
  have hK : star K = K := (delayMaskedQuartic_selfAdjoint p A d.windows n _).star_eq
  have hT : star T = -T := occupationRadialCarrier_adjoint x ϑ _ (delayWidthValid d)
  have hC : star C = -C := by
    simp only [C, star_add, star_mul, hK, hT, mul_neg, neg_mul, neg_add]
    rw [add_comm]
  have hE : star (P * C * P) = -(P * C * P) := by
    simp only [star_mul, hP, hC, neg_mul, mul_neg, mul_assoc]
  have hα : star (-1 / 4 : ℂ) = (-1 / 4 : ℂ) := by simp
  rw [skewAdjoint.mem_iff]
  change star (U * ((-1 / 4 : ℂ) • (P * C * P)) * U) =
    -(U * ((-1 / 4 : ℂ) • (P * C * P)) * U)
  rw [star_mul, star_mul, hU, star_smul, hα, hE, smul_neg]
  simp only [neg_mul, mul_neg, mul_assoc]

/-- The unitary time-s exponential of the actual fixed-piece circle generator. -/
theorem delayCircleEvolution_unitary (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (s : ℝ) :
    exp (s • delayCircleGenerator p A d ϑ n a) ∈ unitary (Op x.H) := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  have h := (skewAdjoint.mem_iff.mp (delayCircleGenerator_skew p A d ϑ n a))
  rw [skewAdjoint.mem_iff, star_smul, h, star_trivial, smul_neg]

/-- The actual fixed-piece circle operator is the derivative at zero
of its bounded exponential, with the canonical sign. -/
theorem delayCircleEvolution_deriv (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (v : x.H.E) :
    HasDerivAt (fun s : ℝ => exp (s • delayCircleGenerator p A d ϑ n a) v)
      (delayCircleGenerator p A d ϑ n a v) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (delayCircleGenerator p A d ϑ n a) 0
  have he := ((ContinuousLinearMap.apply ℂ x.H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h
  simpa [Function.comp_def] using he

/-- The free translates of the actual fixed-piece delayed exponential
have the signed half-quartic limits in every shifted energy power graph.
The delayed factor in the canonical pulse uses comparison time s = -1. -/
theorem delayCircleEvolution_graph_tendsto (p : Packets x) (A : CollisionData)
    {M : UpperMesh} (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (s q : ℝ)
    (out : Bool) (v : x.H.E) :
    let K := delayPieceQuartic p A d n a
    let Y := (-(if out then Complex.I else -Complex.I) / 2) • (Pna x d n a * K * Pna x d n a)
    ∃ y : ℝ → x.H.E,
      (∀ t, Graph (x.F.energy.power q)
        (delayFreeConjugate x (exp (s • delayCircleGenerator p A d ϑ n a)) t v -
          exp (s • Y) v) (y t)) ∧ Tendsto y (times out) (𝓝 0) := by
  let P := Pna x d n a
  let K := delayPieceQuartic p A d n a
  let T := (delayPieceCarrier x d ϑ).op
  let X := delayCircleGenerator p A d ϑ n a
  let Y : Op x.H := (-(if out then Complex.I else -Complex.I) / 2) • (P * K * P)
  let R := delayPieceEnergyCap c d.windows n a
  let S := Icc 0 R
  have hX (w : x.H.E) : x.F.energy.P S ((s • X) w) = (s • X) w := by
    change x.F.energy.P S (((s : ℂ) • X) w) = ((s : ℂ) • X) w
    simp only [X, delayCircleGenerator, delayTotalUnsandwiched, smul_apply, mul_apply_eq_comp,
      sub_apply, one_apply_eq_self, map_sub, map_smul, S, R, delayPna_energyProjection,
      delayLna_energyProjection]
  have hY (w : x.H.E) : x.F.energy.P S ((s • Y) w) = (s • Y) w := by
    change x.F.energy.P S (((s : ℂ) • Y) w) = ((s : ℂ) • Y) w
    simp only [Y, P, S, R, smul_apply, mul_apply_eq_comp, map_smul, delayPna_energyProjection]
  have h (w : x.H.E) : Tendsto (fun t => delayFreeConjugate x X t w) (times out) (𝓝 (Y w)) :=
    delayLna_sandwich_tendsto x d n a out (delayTotalUnsandwiched x d n a T K) Y
      (delayTotalUnsandwiched_tendsto x d n a ϑ (delayWidthValid d) K
        (delayMaskedQuartic_free_commute p A d.windows n _) out) w
  have hs (w : x.H.E) :
      Tendsto (fun t => delayFreeConjugate x (s • X) t w) (times out) (𝓝 ((s • Y) w)) := by
    change Tendsto (fun t => delayFreeConjugate x ((s : ℂ) • X) t w) (times out)
      (𝓝 (((s : ℂ) • Y) w))
    simpa only [delayFreeConjugate_smul, smul_apply] using (h w).const_smul (s : ℂ)
  exact delayExp_graph_tendsto x measurableSet_Icc
    (delayPieceEnergyCap_nonneg c d.windows n a) Set.Subset.rfl
    (s • X) (s • Y) (times out) hX hY hs q v

end QG.Scalar.Scattering
