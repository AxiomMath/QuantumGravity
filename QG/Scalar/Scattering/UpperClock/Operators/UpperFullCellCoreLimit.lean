import QG.Scalar.Scattering.UpperClock.Operators.UpperCellPairEstimate
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
import QG.Scalar.Scattering.Collision.Generators.FullCollisionBounds

/-! The upper-cell core derivative converges for the full signed generator.
Only its two inputs require a fixed occupation bound. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay RadialGroup QG.Scalar.Scattering

open private cellCountP countP countCoreInput cellCountP_count cellCountP_contract
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private collisionColumn collisionColumn_graph cellRadial_cell_left generator_cell_graph
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private realized_generator_norm_of_form from QG.Scalar.Scattering.UpperClock.Operators.UpperCellPairEstimate
open private upperCellCount_free upperCellCount_fixes upperCompress_tendsto upperRadial_tendsto
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellLimit
open private lowerClock_free_graph lowerClock_free_finiteCount lowerClock_graph_high_input
  lowerClock_graph_high_output lowerClock_high_finiteCount from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private delayFreeConjugate_bound tendsto_apply_uniformly_bounded
  from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}
variable {p : Packets x} {A : CollisionData} {full : Bool}

private def upperCellInputColumn (g : GeneratorLaw p A full)
    (hb : CollisionLiftCountBound p (prescribedBlock A c full)) (j N : ℕ) : Op x.H :=
  let E := c.mass * M.edge (j+1)
  let C := (hb E).choose
  let K := collisionColumn g 1 (fun _ h => by simpa only [one_apply_eq_self] using h)
  (K.comp (countCoreInput x M j N)).mkContinuous (C * ((N : ℝ) + 1)) fun v => by
    have hv := collisionColumn_graph g (1 : Op x.H)
      (fun _ h => by simpa only [one_apply_eq_self] using h) (countCoreInput x M j N v)
    rw [one_apply_eq_self] at hv
    have hn := realized_generator_norm_of_form g E C (hb E).choose_spec.1
      (hb E).choose_spec.2 N (cellProjection_boundedEnergy x M j (countP x N v))
      (cellCountP_count x M j N v) hv
    exact hn.trans (mul_le_mul_of_nonneg_left (cellCountP_contract x M j N v)
      (mul_nonneg (hb E).choose_spec.1 (by positivity)))

private theorem upperCellInputColumn_graph (g : GeneratorLaw p A full)
    (hb : CollisionLiftCountBound p (prescribedBlock A c full)) (j N : ℕ) (v : x.H.E) :
    Graph x.K.operator (cellCountP x M j N v) (upperCellInputColumn (M := M) g hb j N v) := by
  have h := collisionColumn_graph g (1 : Op x.H)
    (fun _ h => by simpa only [one_apply_eq_self] using h) (countCoreInput x M j N v)
  rwa [one_apply_eq_self] at h

/-- The exact compressed upper action tends to the signed half generator
on the physical cell, including all changes in output occupation. -/
theorem upperCellAction_free_tendsto_of_liftBound (g : GeneratorLaw p A full)
    (hb : CollisionLiftCountBound p (prescribedBlock A c full)) (R : Data d V)
    (j : ℕ) (out : Bool) (u : collisionCoreSubmodule x)
    (hu : cellProjection x M j u = u) (y : x.H.E) (hy : Graph x.K.operator u y) :
    Tendsto (fun t => x.F.free (-t)
      (upperCellAction g R.frame (compressionCount_of_data R) R.total j (lowerClock_freeCore t u)))
      (times out) (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • y)) := by
  let N := u.property.choose
  let s : ℂ := if out then Complex.I else -Complex.I
  let D := compress d V R.frame j
  let B := cellRadial (M := M) R.total j
  let P := cellProjection x M j
  let K := upperCellInputColumn (M := M) g hb j N
  let F (L : Op x.H) (t : ℝ) := delayFreeConjugate x L t
  have huN : finiteCount x N u := u.property.choose_spec.choose_spec.2
  have hK (v : x.H.E) : Graph x.K.operator (cellCountP x M j N v) (K v) :=
    upperCellInputColumn_graph (M := M) g hb j N v
  have hKgraph {v w : x.H.E} (hvP : P v = v) (hvN : finiteCount x N v)
      (hw : Graph x.K.operator v w) : K v = w := by
    have h := hK v
    rw [upperCellCount_fixes j N hvP hvN] at h
    exact QG.Spectral.graphUnique h hw
  have hKy : K u = y := hKgraph hu huN hy
  have hyP : P y = y := by
    have h := generator_cell_graph (M := M) g j hy
    rw [hu] at h
    exact QG.Spectral.graphUnique h hy
  have hyhi := lowerClock_graph_high_output g hy
  have hKfree (t : ℝ) (v : x.H.E) : K (x.F.free t v) = x.F.free t (K v) := by
    have h := hK (x.F.free t v)
    rw [upperCellCount_free j N] at h
    exact QG.Spectral.graphUnique h (lowerClock_free_graph g t (hK v))
  have hd (t : ℝ) : P (D (x.F.free t u)) = D (x.F.free t u) := by
    have hP : P (x.F.free t u) = x.F.free t u := by
      change x.F.energy.P (cellEvent c M j) (x.F.free t u) = x.F.free t u
      rw [delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j)]
      exact congrArg (x.F.free t) hu
    exact (DFunLike.congr_fun (compress_cell_commute R.frame j).symm.eq _).trans
      (congrArg D hP)
  have hdN (t : ℝ) : finiteCount x N (D (x.F.free t u)) :=
    compress_finiteCount R.frame (compressionCount_of_data R) j N (lowerClock_free_finiteCount t huN)
  have hhigh : K (P (fockHighCountProjection x.F u)) = y := by
    apply hKgraph
    · exact DFunLike.congr_fun (cellProjection_idempotent x M j) _
    · exact cellProjection_count x M j N (lowerClock_high_finiteCount _ huN)
    · have h := generator_cell_graph (M := M) g j (lowerClock_graph_high_input g hy)
      rwa [hyP] at h
  have hD := (upperCompress_tendsto R j out (u : x.H.E)).1
  have hKD := ((K.continuous.tendsto _).comp hD)
  change Tendsto (fun t => K (F D t u)) _ (𝓝 (K u)) at hKD
  rw [hKy] at hKD
  have h₁ := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x B) hKD
    (upperRadial_tendsto R j out y)
  have h₂ := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x B) hD
    (upperRadial_tendsto R j out (u : x.H.E))
  have h₂' := ((K.continuous.tendsto _).comp h₂)
  change Tendsto _ _ (𝓝 (s • P (fockHighCountProjection x.F (P y)))) at h₁
  change Tendsto _ _ (𝓝 (K (s • P (fockHighCountProjection x.F (P u))))) at h₂'
  rw [hyP, hyhi, hyP] at h₁
  rw [hu, map_smul, hhigh] at h₂'
  have hlast := tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x D.adjoint)
    (h₁.add h₂') (upperCompress_tendsto R j out (s • y + s • y)).2
  have hout := hlast.const_smul (-(1 / 4 : ℂ))
  have hphase : (-(1 / 4 : ℂ)) • (s • y + s • y) =
      (if out then -Complex.I/2 else Complex.I/2) • y := by
    rw [← add_smul, smul_smul]
    congr 1
    cases out <;> simp [s] <;> ring
  rw [hphase] at hout
  apply hout.congr
  intro t
  let z := lowerClock_freeCore t u
  let hDcore (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore R.frame
    (compressionCount_of_data R) j hw
  let hBDcore (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) R.total j (hDcore w hw)
  have e₁ : K (D (x.F.free t u)) = collisionColumn g D hDcore z :=
    hKgraph (hd t) (hdN t) (collisionColumn_graph g D hDcore z)
  have e₂ : K (B (D (x.F.free t u))) = collisionColumn g (B * D) hBDcore z :=
    hKgraph (cellRadial_cell_left R.total j _) (cellRadial_finiteCount R.total j N (hdN t))
      (collisionColumn_graph g (B * D) hBDcore z)
  change (-(1/4 : ℂ)) • F D.adjoint t (F B t (K (F D t u)) +
    K (F B t (F D t u))) = x.F.free (-t) ((-(1/4 : ℂ)) •
      D.adjoint (B (collisionColumn g D hDcore z) + collisionColumn g (B * D) hBDcore z))
  rw [map_smul]
  simp only [F, delayFreeConjugate_apply, hKfree, delay_free_cancel, ← map_add, e₁, e₂]

end QG.Canonical.UpperClock
