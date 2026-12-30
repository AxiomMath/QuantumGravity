import QG.Scalar.Measurements.Stations.Pulses.StationMomentAxis
import QG.Scalar.Measurements.Stations.Pulses.StationMomentShift
import QG.Spectral.Core

/-! Pullback of a shifted quadratic through weak identities on two invariant submodules. -/

noncomputable section
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Spectral QG.Recognition

set_option autoImplicit false

private theorem stationMomentPull_contract {α β X : Type} [Fintype α] [Fintype β]
    [AddCommMonoid X] [Module ℂ X] (r : β → ℝ) (B : Matrix β α ℝ) (f : α → X) :
    (∑ i, (r i : ℂ) • ∑ j, (B i j : ℂ) • f j) =
      ∑ j, ((r ᵥ* B) j : ℂ) • f j := by
  simp only [Matrix.vecMul_apply_eq_sum, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

variable {H K : Hilbert} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem stationMomentPull_axes (R : ι × Bool → Module.End ℂ H.E)
    (P : Matrix (ι × Bool) (κ × Bool) ℝ) (M : Matrix (κ × Bool) (κ × Bool) ℝ) (v : H.E) :
    (∑ i, ∑ j, (M i j : ℂ) • stationMomentAxis R (P.col i) (stationMomentAxis R (P.col j) v)) =
      stationMomentRaw R (P*M*Pᵀ) v := by
  simp only [stationMomentAxis, stationMomentRaw, Matrix.col_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Module.End.mul_apply, map_sum, map_smul]
  calc
    _ = ∑ i, ∑ a, (P a i : ℂ) • (∑ j, (M i j : ℂ) • ∑ b, (P b j : ℂ) • R a (R b v)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.smul_sum]
      calc
        _ = ∑ j, ∑ a, ∑ b, (M i j : ℂ) • (P b j : ℂ) • (P a i : ℂ) • R a (R b v) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun b _ => ?_
          simp only [smul_smul]
          congr 1
          ring
    _ = ∑ a, ∑ i, (P a i : ℂ) • (∑ j, (M i j : ℂ) • ∑ b, (P b j : ℂ) • R a (R b v)) :=
      Finset.sum_comm
    _ = ∑ a, ∑ i, (P a i : ℂ) • (∑ b, ((M * Pᵀ) i b : ℂ) • R a (R b v)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      exact congrArg ((P a i : ℂ) • ·)
        (stationMomentPull_contract (M.row i) Pᵀ (fun b => R a (R b v)))
    _ = ∑ a, ∑ b, ((P * (M * Pᵀ)) a b : ℂ) • R a (R b v) :=
      Finset.sum_congr rfl fun a _ =>
        stationMomentPull_contract (P.row a) (M * Pᵀ) (fun b => R a (R b v))
    _ = _ := by rw [Matrix.mul_assoc]

theorem stationMomentPull (E : Submodule ℂ H.E) (D : Submodule ℂ K.E)
    (R : ι × Bool → Module.End ℂ H.E) (S : κ × Bool → Module.End ℂ K.E)
    (hr : ∀ i v, v ∈ E → R i v ∈ E) (hs : ∀ i z, z ∈ D → S i z ∈ D)
    (V : H.E →ₗ[ℂ] K.E) (P : Matrix (ι × Bool) (κ × Bool) ℝ)
    (hp : ∀ i v, v ∈ E → ∀ z ∈ D,
      ⟪S i z,V v⟫_ℂ = ⟪z,V (stationMomentAxis R (P.col i) v)⟫_ℂ)
    (M : Matrix (κ × Bool) (κ × Bool) ℝ) (hm : Mᵀ = M)
    (μ : ℝ) (v : H.E) (hv : v ∈ E) :
    let w := stationMomentShift R (P * M * Pᵀ) μ v
    w ∈ E ∧ (∀ z ∈ D, ⟪stationMomentShift S M μ z,V v⟫_ℂ = ⟪z,V w⟫_ℂ) ∧
      ∀ (G : Spectrum K), IsGraphCore G.operator (D : Set K.E) →
        (∀ z ∈ D, Graph G.operator z (stationMomentShift S M μ z)) →
        Graph G.operator (V v) (V w) := by
  let w := stationMomentShift R (P*M*Pᵀ) μ v
  change w ∈ E ∧ (∀ z ∈ D, ⟪stationMomentShift S M μ z,V v⟫_ℂ = ⟪z,V w⟫_ℂ) ∧ _
  have haxis (i : κ × Bool) : stationMomentAxis R (P.col i) v ∈ E := by
    simp only [stationMomentAxis, LinearMap.sum_apply, LinearMap.smul_apply]
    exact E.sum_mem fun j _ => E.smul_mem _ (hr j v hv)
  have hw : w ∈ E := by
    simp only [w, stationMomentShift, stationMomentRaw, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply]
    exact E.sub_mem (E.sum_mem fun i _ => E.sum_mem fun j _ =>
      E.smul_mem _ (hr i _ (hr j v hv))) (E.smul_mem _ hv)
  have hraw (z : K.E) (hz : z ∈ D) :
      ⟪stationMomentRaw S M z,V v⟫_ℂ = ⟪z,V (stationMomentRaw R (P*M*Pᵀ) v)⟫_ℂ := by
    rw [← stationMomentPull_axes R P M v]
    simp only [stationMomentRaw, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, map_sum, map_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show M j i = M i j from congrFun (congrFun hm i) j]
    exact congrArg ((M i j : ℂ) * ·)
      ((hp i v hv (S j z) (hs j z hz)).trans
        (hp j (stationMomentAxis R (P.col i) v) (haxis i) z hz))
  have hweak (z : K.E) (hz : z ∈ D) :
      ⟪stationMomentShift S M μ z,V v⟫_ℂ = ⟪z,V w⟫_ℂ := by
    simp only [w, stationMomentShift, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
      map_sub, map_smul, inner_sub_right, inner_smul_right, hraw z hz]
  refine ⟨hw, hweak, fun G hcore hG => ?_⟩
  apply (hcore.test (G.real id measurable_id) _ _).mpr
  intro z hz y hy
  rw [← graphUnique (hG z hz) hy]
  simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (hweak z hz)).symm

end QG.Scalar.Measurements.Stations
