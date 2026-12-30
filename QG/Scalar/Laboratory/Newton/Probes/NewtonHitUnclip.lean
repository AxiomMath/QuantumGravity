import QG.Boson.Free
import QG.Recognition.Uniform
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Removal of growing physical energy windows in weak matrix elements. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

/-- When the growing energy compressions converge strongly, uniform bounds
on all fixed energy compressions give weak convergence of the original sequence. -/
theorem newton_hit_energy_unclip (ħ : ℝ) {a C : ℝ} (ha : 0 < a)
    (X : ℕ → Op completedHilbert) (Y : Op completedHilbert) :
    let P (j : ℕ) := (completedSectors.fock ħ).energy.P (Iic (a * ((j : ℝ) + 1)))
    (∀ k j, ‖P j * X k * P j‖ ≤ C) →
    (∀ v, Tendsto (fun k => (P (k + 1) * X k * P (k + 1)) v) atTop (𝓝 (Y v))) →
    ∀ u v, Tendsto (fun k => ⟪u, X k v⟫_ℂ) atTop (𝓝 ⟪u, Y v⟫_ℂ) := by
  intro P hBound hDiag
  let E := (completedSectors.fock ħ).energy
  have hTop : Tendsto (fun j : ℕ => a * ((j : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have hP (v : completedHilbert.E) : Tendsto (fun j => P j v) atTop (𝓝 v) := by
    have h := boundedTendsto E (l := (atTop : Filter ℕ))
      (u := fun j => ind (Iic (a * ((j : ℝ) + 1))))
      (fun _ => indBB measurableSet_Iic) bbOne v (C := 1)
    rw [boundedOne E v] at h
    simp_rw [boundedInd E measurableSet_Iic] at h
    refine h (Eventually.of_forall fun j => ae_of_all _ fun e => ?_) (ae_of_all _ fun e => ?_)
    · by_cases he : e ∈ Iic (a * ((j : ℝ) + 1)) <;> simp [ind, he]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hTop.eventually_ge_atTop e] with j hj
      simp [ind, hj]
  have hProject (j : ℕ) : IsStarProjection (P j) := by
    let I := Iic (a * ((j : ℝ) + 1))
    have hI := E.inter I I measurableSet_Iic measurableSet_Iic
    rw [inter_self] at hI
    exact ⟨hI.symm, E.symm I measurableSet_Iic⟩
  have hNorm (j : ℕ) : ‖P j‖ ≤ 1 := (hProject j).norm_le
  have hC : 0 ≤ C := (norm_nonneg _).trans (hBound 0 0)
  have hX (k : ℕ) : ‖X k‖ ≤ C := by
    apply (X k).opNorm_le_bound hC
    intro v
    have hMoving := movingInput (B := (1 : Op completedHilbert)) hNorm
      (fun z => by simpa only [one_apply_eq_self] using hP z)
      (((X k).continuous.tendsto v).comp (hP v))
    have hComp : Tendsto (fun j => (P j * X k * P j) v) atTop (𝓝 (X k v)) := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self, Function.comp_apply] using hMoving
    exact le_of_tendsto hComp.norm (Eventually.of_forall fun j =>
      (P j * X k * P j).le_of_opNorm_le (hBound k j) v)
  intro u v
  let R (k : ℕ) := P (k + 1)
  have hR (z : completedHilbert.E) : Tendsto (fun k => R k z) atTop (𝓝 z) :=
    (hP z).comp (tendsto_add_atTop_nat 1)
  have hDefect (z : completedHilbert.E) :
      Tendsto (fun k => ‖z - R k z‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := z)).sub (hR z)).norm
  have hTest : Tendsto (fun k => ⟪u, (R k * X k * R k) v⟫_ℂ) atTop (𝓝 ⟪u, Y v⟫_ℂ) :=
    (tendsto_const_nhds (x := u)).inner (hDiag v)
  have hError : Tendsto (fun k => ‖u - R k u‖ * (C * ‖v‖) + ‖u‖ * (C * ‖v - R k v‖))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hDefect u).mul_const (C * ‖v‖)).add (((hDefect v).const_mul C).const_mul ‖u‖)
  apply hTest.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hError
  rw [dist_comm, dist_eq_norm]
  change ‖⟪u, X k v⟫_ℂ - ⟪u, R k (X k (R k v))⟫_ℂ‖ ≤ _
  have hAdj : (R k).adjoint = R k := (hProject (k + 1)).isSelfAdjoint.adjoint_eq
  rw [← ContinuousLinearMap.adjoint_inner_left (R k), hAdj]
  rw [← sub_add_sub_cancel ⟪u, X k v⟫_ℂ ⟪R k u, X k v⟫_ℂ ⟪R k u, X k (R k v)⟫_ℂ,
    ← inner_sub_left, ← inner_sub_right, ← map_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((X k).le_of_opNorm_le (hX k) v) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (by simpa only [one_mul] using (R k).le_of_opNorm_le (hNorm (k + 1)) u)
        ((X k).le_of_opNorm_le (hX k) _) (norm_nonneg _) (norm_nonneg _))

end QG.Scalar.Laboratory
