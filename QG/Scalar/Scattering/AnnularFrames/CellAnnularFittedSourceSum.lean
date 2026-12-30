import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceFinite

/-! The global fitted source projection assembled from the closed
finite-list spans of the original upper cells. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private fittedSourceCellSpace_closed fittedSourceCellSpace_spatial_invariant
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (R : Fit d V)
    (massFloor high : ℝ) {l : ℕ → ℕ} (v : ∀ j, Fin (l j) → x.H.E)

/-- The countably assembled source subspace on the original carrier. -/
def fittedSourceSpace : Submodule ℂ x.H.E :=
  (⨆ j, fittedSourceCellSpace R massFloor high j (v j)).topologicalClosure

private instance fittedSourceSpace_closed :
    IsClosed (fittedSourceSpace R massFloor high v : Set x.H.E) :=
  Submodule.isClosed_topologicalClosure _

/-- The orthogonal source projection on the original physical Fock space. -/
def fittedSourceProjection : Op x.H :=
  (fittedSourceSpace R massFloor high v).starProjection

theorem fittedSourceProjection_isProjection : IsProjection (fittedSourceProjection R massFloor high v) := by
  have h := isStarProjection_starProjection (U := fittedSourceSpace R massFloor high v)
  exact ⟨h.2, h.1⟩

private theorem fittedSourceCellSpace_le (j : ℕ) :
    fittedSourceCellSpace R massFloor high j (v j) ≤ fittedSourceSpace R massFloor high v :=
  (le_iSup (fun k => fittedSourceCellSpace R massFloor high k (v k)) j).trans
    (Submodule.le_topologicalClosure _)

private theorem fittedSourceProjection_cell_fixed (j : ℕ) :
    fittedSourceProjection R massFloor high v *
      fittedSourceCellProjection R massFloor high j (v j) =
      fittedSourceCellProjection R massFloor high j (v j) := by
  apply ContinuousLinearMap.ext
  intro z
  exact (fittedSourceSpace R massFloor high v).starProjection_eq_self_iff.mpr
    (fittedSourceCellSpace_le R massFloor high v j
      ((fittedSourceCellSpace R massFloor high j (v j)).starProjection_apply_mem z))

private theorem left_mul_fittedSourceProjection (T : Op x.H)
    (hT : ∀ j, T * fittedSourceCellProjection R massFloor high j (v j) =
      fittedSourceCellProjection R massFloor high j (v j)) :
    T * fittedSourceProjection R massFloor high v = fittedSourceProjection R massFloor high v := by
  let U := fittedSourceSpace R massFloor high v
  have hU : U ≤ (T - 1).ker := by
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro j z hz
      let S := fittedSourceCellSpace R massFloor high j (v j)
      change z ∈ S at hz
      have hSz : S.starProjection z = z := S.starProjection_eq_self_iff.mpr hz
      have h : T (S.starProjection z) = S.starProjection z := DFunLike.congr_fun (hT j) z
      rw [hSz] at h
      change T z - z = 0
      exact sub_eq_zero.mpr h
    · exact ContinuousLinearMap.isClosed_ker _
  apply ContinuousLinearMap.ext
  intro z
  have h := hU (U.starProjection_apply_mem z)
  change T (U.starProjection z) - U.starProjection z = 0 at h
  exact sub_eq_zero.mp h

/-- The global fitted source obeys the two-sided target subprojection and
the same physical mass and high thresholds in every cell. -/
theorem fittedSourceProjection_fixed :
    let Q := fittedSourceProjection R massFloor high v
    R.X * Q = Q ∧ Q * R.X = Q ∧ massCut x massFloor * Q = Q ∧ upperCut x high * Q = Q := by
  let Q := fittedSourceProjection R massFloor high v
  have hX := left_mul_fittedSourceProjection R massFloor high v R.X
    (fun j => (fittedSourceCellProjection_fixed R massFloor high j (v j)).1)
  have hX' := congrArg star hX
  rw [star_mul, R.projection.1.star_eq, (fittedSourceProjection_isProjection R massFloor high v).1.star_eq]
    at hX'
  exact ⟨hX, hX', left_mul_fittedSourceProjection R massFloor high v _
    (fun j => (fittedSourceCellProjection_fixed R massFloor high j (v j)).2.2.1),
    left_mul_fittedSourceProjection R massFloor high v _
      (fun j => (fittedSourceCellProjection_fixed R massFloor high j (v j)).2.2.2.1)⟩

private theorem freeCell_mul_freeCell {i j : ℕ} (hij : i ≠ j) :
    cellProjection x M i * cellProjection x M j = 0 := by
  change x.F.energy.P (cellEvent c M i) * x.F.energy.P (cellEvent c M j) = 0
  rw [← x.F.energy.inter _ _ (cellEvent_measurable c M i) (cellEvent_measurable c M j),
    disjoint_iff_inter_eq_empty.mp (cellEvent_pairwiseDisjoint c M hij), jointEvent_empty]

/-- The global source projection has exactly the selected finite-list
projection in each free cell, in either order of composition. -/
theorem fittedSourceProjection_cell (j : ℕ) :
    let Q := fittedSourceProjection R massFloor high v
    let U := fittedSourceCellProjection R massFloor high j (v j)
    cellProjection x M j * Q = U ∧ Q * cellProjection x M j = U := by
  let Q := fittedSourceProjection R massFloor high v
  let U := fittedSourceCellProjection R massFloor high j (v j)
  let P := cellProjection x M j
  let F := fittedSourceSpace R massFloor high v
  let S := fittedSourceCellSpace R massFloor high j (v j)
  have hP (i : ℕ) : cellProjection x M i * fittedSourceCellProjection R massFloor high i (v i) =
      fittedSourceCellProjection R massFloor high i (v i) :=
    (fittedSourceCellProjection_fixed R massFloor high i (v i)).2.2.2.2.1
  have hMap : F ≤ S.comap P.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro i z hz
      let S₀ := fittedSourceCellSpace R massFloor high i (v i)
      have h₀ := S₀.starProjection_eq_self_iff.mpr hz
      have he : cellProjection x M i z = z := by
        have h := DFunLike.congr_fun (hP i) z
        change cellProjection x M i (S₀.starProjection z) = S₀.starProjection z at h
        rwa [h₀] at h
      change P z ∈ S
      by_cases hij : j = i
      · subst i
        rw [show P z = z from he]
        exact hz
      · rw [← he, show P (cellProjection x M i z) = 0 from
          DFunLike.congr_fun (freeCell_mul_freeCell (x := x) (M := M) hij) z]
        exact S.zero_mem
    · exact (fittedSourceCellSpace_closed R massFloor high j (v j)).preimage P.continuous
  have h : U * (P * Q) = P * Q := by
    apply ContinuousLinearMap.ext
    intro z
    exact S.starProjection_eq_self_iff.mpr (hMap (F.starProjection_apply_mem z))
  have hUQ : U * Q = U := by
    have he := congrArg star (fittedSourceProjection_cell_fixed R massFloor high v j)
    rwa [star_mul, (fittedSourceProjection_isProjection R massFloor high v).1.star_eq,
      (fittedSourceCellProjection_isProjection R massFloor high j (v j)).1.star_eq] at he
  have hUP : U * P = U := by
    have he := congrArg star (hP j)
    rwa [star_mul, (cellProjection_selfAdjoint x M j).star_eq,
      (fittedSourceCellProjection_isProjection R massFloor high j (v j)).1.star_eq] at he
  have hPQ : P * Q = U := by rw [← h, ← mul_assoc, hUP, hUQ]
  have hQP := congrArg star hPQ
  rw [star_mul, (cellProjection_selfAdjoint x M j).star_eq,
    (fittedSourceProjection_isProjection R massFloor high v).1.star_eq,
    (fittedSourceCellProjection_isProjection R massFloor high j (v j)).1.star_eq] at hQP
  exact ⟨hPQ, hQP⟩

theorem fittedSourceProjection_count (j : ℕ) :
    let Q := fittedSourceProjection R massFloor high v
    countCut x M j * (cellProjection x M j * Q) = cellProjection x M j * Q := by
  dsimp only
  rw [(fittedSourceProjection_cell R massFloor high v j).1]
  exact (fittedSourceCellProjection_fixed R massFloor high j (v j)).2.2.2.2.2

theorem fittedSourceProjection_commutes_spatial (D : Set Space3) (hD : MeasurableSet D) :
    Commute (fittedSourceProjection R massFloor high v) (x.F.charge.P (Prod.snd ⁻¹' D)) := by
  let U := fittedSourceSpace R massFloor high v
  let Q := fittedSourceProjection R massFloor high v
  let E := x.F.charge.P (Prod.snd ⁻¹' D)
  have hMap : U ≤ U.comap E.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro j z hz
      exact fittedSourceCellSpace_le R massFloor high v j
        (fittedSourceCellSpace_spatial_invariant R massFloor high j (v j) D hD _ hz)
    · exact (fittedSourceSpace_closed R massFloor high v).preimage E.continuous
  have hfix : Q * (E * Q) = E * Q := by
    apply ContinuousLinearMap.ext
    intro z
    exact U.starProjection_eq_self_iff.mpr (hMap (U.starProjection_apply_mem z))
  have he := congrArg star hfix
  rw [star_mul, star_mul, (x.F.charge.symm _ (measurable_snd hD)).star_eq,
    (fittedSourceProjection_isProjection R massFloor high v).1.star_eq] at he
  change Q * E = E * Q
  rw [← he, mul_assoc, hfix]

/-- A single projection approximates the exact source cut on every
supplied compact cell list, with a separately prescribed tolerance. -/
theorem exists_fittedSourceProjection_approx_cells
    (L : ℕ → Set x.H.E) (hL : ∀ j, IsCompact (L j))
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ l : ℕ → ℕ, ∃ tests : ∀ j, Fin (l j) → x.H.E,
      (∀ j a, tests j a ∈ L j) ∧
        ∀ j u, u ∈ L j → ‖fittedSourceCut R massFloor high j u -
          cellProjection x M j (fittedSourceProjection R massFloor high tests u)‖ < ε j := by
  choose l tests hmem happrox using fun j =>
    exists_fittedSourceCellProjection_approx R massFloor high j (L j) (hL j) (hε j)
  refine ⟨l, tests, hmem, fun j u hu => ?_⟩
  have h := DFunLike.congr_fun (fittedSourceProjection_cell R massFloor high tests j).1 u
  change cellProjection x M j (fittedSourceProjection R massFloor high tests u) =
    fittedSourceCellProjection R massFloor high j (tests j) u at h
  rw [h]
  exact happrox j u hu

end QG.Scalar.Scattering.AnnularFrame
