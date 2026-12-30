import QG.Scalar.Scattering.Products.OrderedPacketLinear
import QG.Scalar.Scattering.Collision.Generators.CollisionUnitary
import QG.Scalar.Scattering.Collision.Generators.FullDatedEnds

/-! Spectral end columns and their stationary comparisons. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
    {z : Residues p f w} {n : ℕ}

/-- The stationary column carries the collision half phase for its time end. -/
def fieldReference (p : Packets x) (out : Bool) (u : Sector n) : x.H.E :=
  collision x (if out then -1 / 2 else 1 / 2) (p.inject n u)

/-- The difference between the dated spectral column and its stationary comparison. -/
def fieldError (M : Ends z) (j : EndKind n) (out : Bool) (t : ℝ) (u : Sector n) : x.H.E :=
  datedEnergyColumn M j t u - fieldReference p out u

theorem fieldReference_linear (p : Packets x) (out : Bool) {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    fieldReference p out (a • u + v) = a • fieldReference p out u + fieldReference p out v := by
  let U := collisionUnitary x (if out then -1 / 2 else 1 / 2)
  change U (p.inject n (a • u + v)) = a • U (p.inject n u) + U (p.inject n v)
  rw [ordered_inject_linear p hu hv a, map_add, map_smul]

theorem fieldReference_norm (p : Packets x) (out : Bool) (u : Sector n) :
    ‖fieldReference p out u‖ = ‖p.inject n u‖ :=
  (collisionUnitary x (if out then -1 / 2 else 1 / 2)).norm_map (p.inject n u)

private theorem datedEnergyColumn_linear (M : Ends z) (j : EndKind n) (t : ℝ) {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    datedEnergyColumn M j t (a • u + v) =
      a • datedEnergyColumn M j t u + datedEnergyColumn M j t v := by
  have hColumn : M.column j t (a • u + v) = a • M.column j t u + M.column j t v := by
    cases j with
    | none => simp only [Ends.column, ordered_inject_linear p hu hv a, map_add, map_smul]
    | some j =>
      obtain ⟨_, hLinear⟩ := M.extendsBy n j t
      exact (hLinear u hu).2 v hv a
  simp only [datedEnergyColumn, hColumn, map_add, map_smul]

theorem fieldError_linear (M : Ends z) (j : EndKind n) (out : Bool) (t : ℝ) {u v : Sector n}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v)) (a : ℂ) :
    fieldError M j out t (a • u + v) = a • fieldError M j out t u + fieldError M j out t v := by
  simp only [fieldError, datedEnergyColumn_linear M j t hu hv a,
    fieldReference_linear p out hu hv a, smul_sub]
  abel

private theorem datedEnergyColumn_bound {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    (hm : OrderedColumns S T M) (j : EndKind n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t u, Ordered (cartesian c u) →
      ‖datedEnergyColumn M j t u‖ ≤ B * normSector (cartesian c u) := by
  cases j with
  | none =>
    refine ⟨1, zero_le_one, fun t u hu => ?_⟩
    simpa only [datedEnergyColumn, Ends.column, free_norm, x.energyMap.norm_map, one_mul] using
      inject_norm_le_normSector p hu
  | some j =>
    obtain ⟨B, hB, hBound⟩ := hm.uniform n j
    refine ⟨B, hB, fun t u hu => ?_⟩
    simpa only [datedEnergyColumn, Ends.column, free_norm, x.energyMap.norm_map] using hBound t u hu

/-- The stationary comparison gives a uniform error bound for both time ends. -/
theorem OrderedColumns.fieldError_bound {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    (hm : OrderedColumns S T M) (j : EndKind n) :
    ∃ C > (0 : ℝ), ∀ out t u, Ordered (cartesian c u) →
      ‖fieldError M j out t u‖ ≤ C * normSector (cartesian c u) := by
  obtain ⟨B, hB, hBound⟩ := datedEnergyColumn_bound hm j
  refine ⟨B + 1, by linarith, fun out t u hu => ?_⟩
  have hReference : ‖fieldReference p out u‖ ≤ normSector (cartesian c u) := by
    rw [fieldReference_norm]
    exact inject_norm_le_normSector p hu
  calc
    ‖fieldError M j out t u‖ ≤ ‖datedEnergyColumn M j t u‖ + ‖fieldReference p out u‖ :=
      norm_sub_le _ _
    _ ≤ B * normSector (cartesian c u) + normSector (cartesian c u) :=
      add_le_add (hBound t u hu) hReference
    _ = (B + 1) * normSector (cartesian c u) := by rw [add_mul, one_mul]

/-- Complete waves give strong convergence of the unmarked spectral column at each end. -/
theorem fieldError_none (M : Ends z) (h : CompleteWaves p f) (out : Bool) (u : Sector n) :
    Tendsto (fun t => fieldError M none out t u) (times out) (𝓝 0) := by
  obtain ⟨Ω, hΩ, _, _⟩ := h
  obtain ⟨hMap, hLim, _, _⟩ := hΩ out (p.inject n u)
  have hTransport := (x.energyMap.continuous.tendsto (Ω out (p.inject n u))).comp hLim
  rw [hMap] at hTransport
  have hSpectral :
      Tendsto (fun t => datedEnergyColumn M none t u) (times out) (𝓝 (fieldReference p out u)) := by
    simpa only [Function.comp_def, wait_energyMap, waveMap, LinearIsometryEquiv.apply_symm_apply,
      datedEnergyColumn, Ends.column, fieldReference] using hTransport
  change Tendsto (fun t => datedEnergyColumn M none t u - fieldReference p out u) (times out) (𝓝 0)
  simpa only [sub_self] using hSpectral.sub (tendsto_const_nhds (x := fieldReference p out u))

end QG.Scalar.Scattering
