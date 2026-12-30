import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSynthesis
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! The finite working projection on the physical moving rows before installation. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open QG.Canonical.MovingProduct (Cell indexAt)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedWorking

private theorem active_dyad_bound (R : ℝ) : ∃ N : ℕ, ∀ j, active R j → j < N := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (eventually_gt_atTop (4 * R)))
  exact ⟨N, fun j hj => lt_of_not_ge fun h => (not_lt_of_ge hj.2) (hN j h)⟩

private theorem index_bound {a : Cell} (h : a.band.Nonempty) :
    a.index ≤ indexAt a.dyad (21 * r a.dyad / 10) := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨hη, hindex⟩ := MovingMesh.mem_band_iff.mp hη
  rw [← hindex]
  unfold indexAt
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_right hη.2.le _) (sq_nonneg _))

private def candidates (N : ℕ) : Finset Cell :=
  (Finset.range N).biUnion fun j =>
    (Finset.range (indexAt j (21 * r j / 10) + 1)).biUnion fun i =>
      (Finset.univ : Finset (Bool × Bool)).image fun sp => ⟨j, sp.1, sp.2, i⟩

private theorem mem_candidates {N : ℕ} {a : Cell} (hN : a.dyad < N) (hband : a.band.Nonempty) :
    a ∈ candidates N := by
  unfold candidates
  refine Finset.mem_biUnion.mpr ⟨a.dyad, Finset.mem_range.mpr hN, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨a.index, Finset.mem_range.mpr (Nat.lt_succ_of_le (index_bound hband)), ?_⟩
  exact Finset.mem_image.mpr ⟨(a.positive, a.parity), Finset.mem_univ _, by cases a; rfl⟩

/-- The signed active cells above the allocation floor, when the radius is ready. -/
def cells (first : ℕ) (R : ℝ) (ready : Prop) (side : Bool) : Finset Cell :=
  (candidates (Classical.choose (active_dyad_bound R))).filter fun a =>
    ready ∧ active R a.dyad ∧ first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.positive = side

theorem mem_cells {first : ℕ} {R : ℝ} {ready : Prop} {side : Bool} {a : Cell} :
    a ∈ cells first R ready side ↔
      ready ∧ active R a.dyad ∧ first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.positive = side := by
  rw [cells, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_candidates (Classical.choose_spec (active_dyad_bound R) _ h.2.1)
    h.2.2.2.1, h⟩⟩

private theorem mate_mate (a : Cell) : a.mate.mate = a := by
  cases a
  simp [Cell.mate]

theorem mate_mem_cells {first : ℕ} {R : ℝ} {ready : Prop} {side : Bool} {a : Cell} :
    a.mate ∈ cells first R ready (!side) ↔ a ∈ cells first R ready side := by
  rw [mem_cells, mem_cells]
  change (ready ∧ active R a.dyad ∧ first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ (!a.positive) = (!side)) ↔ _
  cases a.positive <;> cases side <;> simp

open GlobalTableSpectrum (floor)
open private orthogonal from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSynthesis

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} {C τ : ℝ} (D : OccupiedReserve x p n C τ)
    (R : ℝ) (ready : Prop) (side : Bool)

local notation "attach[" a "]" => OccupiedReserve.attachment D a
local notation "read[" a "]" => ContinuousLinearMap.adjoint (LinearIsometry.toContinuousLinearMap attach[a])
local notation "P[" a "]" => projector attach[a]

theorem inner_apart :
    Pairwise (fun a z => ∀ u v, ⟪attach[a] u, attach[z] v⟫_ℂ = 0) :=
  orthogonal D

theorem apart : Pairwise (fun a z => P[a] * P[z] = 0) :=
  MovingReserveSum.apart _ (inner_apart D)

theorem reflected (a : Cell) (v : x.H.E) :
    x.θ.boundary.symmetry.mate (P[a] v) = P[a.mate] (x.θ.boundary.symmetry.mate v) := by
  apply MovingReserveReflection.reflected
  · exact fun u => ⟨MovingCellMate.input u, (D.mate_attachment a u).symm⟩
  · intro u
    have h : ∀ z, z = a → ∀ w, ∃ u, attach[z] w = attach[a] u := by
      rintro _ rfl w
      exact ⟨w, rfl⟩
    obtain ⟨w, hw⟩ := h _ (mate_mate a) (MovingCellMate.input u)
    exact ⟨w, (D.mate_attachment a.mate u).symm.trans hw⟩

/-- The orthogonal sum of the working row projections on the original Fock space. -/
def reserveWorking : Op x.H := ∑ a ∈ cells (floor n) R ready side, P[a]

theorem working_apply (v : x.H.E) :
    reserveWorking D R ready side v = ∑ a ∈ cells (floor n) R ready side, P[a] v := by
  rw [reserveWorking, sum_apply]

theorem working_project : IsStarProjection (reserveWorking D R ready side) := by
  unfold reserveWorking
  induction cells (floor n) R ready side using Finset.induction_on with
  | empty => simp
  | insert a s ha hs =>
    rw [Finset.sum_insert ha]
    apply (QG.Scalar.Records.projector_star attach[a]).add hs
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun z hz => apart D (fun h => ha (h ▸ hz))

private theorem projector_attach_same (a : Cell) (u : (OccupiedSynthesis.E c n a).E) :
    P[a] (attach[a] u) = attach[a] u := by
  change attach[a] (read[a] (attach[a] u)) = _
  rw [adjointIso]

private theorem projector_attach_ne {a z : Cell} (haz : a ≠ z) (u : (OccupiedSynthesis.E c n z).E) :
    P[a] (attach[z] u) = 0 := by
  rw [← projector_attach_same D z u]
  exact DFunLike.congr_fun (apart D haz) (attach[z] u)

theorem moving_working : D.fixed.moving * reserveWorking D R ready side = reserveWorking D R ready side := by
  apply ContinuousLinearMap.ext
  intro v
  change D.fixed.moving (reserveWorking D R ready side v) = _
  rw [working_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact D.moving a (read[a] v)

theorem working_attach (a : Cell) (ha : a ∈ cells (floor n) R ready side)
    (u : (OccupiedSynthesis.E c n a).E) : reserveWorking D R ready side (attach[a] u) = attach[a] u := by
  rw [working_apply, Finset.sum_eq_single_of_mem a ha fun z _ hz => projector_attach_ne D hz u]
  exact projector_attach_same D a u

private theorem read_projector_ne {a z : Cell} (haz : a ≠ z) (v : x.H.E) :
    read[a] (P[z] v) = 0 := by
  apply attach[a].injective
  change (P[a] * P[z]) v = attach[a] 0
  rw [apart D haz, map_zero, zero_apply]

theorem adjoint_working (a : Cell) (v : x.H.E) :
    read[a] (reserveWorking D R ready side v) = if a ∈ cells (floor n) R ready side then read[a] v else 0 := by
  rw [working_apply, map_sum]
  split_ifs with ha
  · rw [Finset.sum_eq_single_of_mem a ha fun z _ hz => read_projector_ne D hz.symm v]
    exact adjointIso attach[a] (read[a] v)
  · refine Finset.sum_eq_zero fun z hz => read_projector_ne D (a := a) (z := z) ?_ v
    intro he
    exact ha (he.symm ▸ hz)

theorem reserveWorking_mate (v : x.H.E) :
    x.θ.boundary.symmetry.mate (reserveWorking D R ready true v) =
      reserveWorking D R ready false (x.θ.boundary.symmetry.mate v) := by
  let mate := RowMate.mateOp x.θ.boundary.symmetry
  change mate (reserveWorking D R ready true v) = reserveWorking D R ready false (mate v)
  rw [working_apply, working_apply, map_sum]
  calc
    _ = ∑ a ∈ cells (floor n) R ready true, P[a.mate] (mate v) :=
      Finset.sum_congr rfl fun a _ => reflected D a v
    _ = _ := by
      apply Finset.sum_bij (fun a _ => a.mate)
      · intro a ha
        exact (mate_mem_cells (side := true)).mpr ha
      · intro a _ z _ he
        simpa only [mate_mate] using congrArg Cell.mate he
      · intro z hz
        refine ⟨z.mate, (mate_mem_cells (side := false)).mpr hz, mate_mate z⟩
      · intro a _
        rfl

theorem working_norm_sq (v : x.H.E) :
    ‖reserveWorking D R ready side v‖ ^ 2 = ∑ a ∈ cells (floor n) R ready side, ‖read[a] v‖ ^ 2 := by
  let W := reserveWorking D R ready side
  have hW := working_project D R ready side
  have hfix : W (W v) = W v := DFunLike.congr_fun hW.isIdempotentElem.eq v
  change ‖W v‖ ^ 2 = _
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← W.adjoint_inner_right,
    hW.isSelfAdjoint.adjoint_eq, hfix]
  change (⟪v, reserveWorking D R ready side v⟫_ℂ).re = _
  rw [working_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (⟪v, (attach[a]).toContinuousLinearMap (read[a] v)⟫_ℂ).re = _
  rw [← (attach[a]).toContinuousLinearMap.adjoint_inner_left]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

end QG.Scalar.Binding.OccupiedWorking

namespace QG.Scalar.Binding.OccupiedWorking

variable {c : Constants} {x : Realized c}
    {b : Radius} {p : Body.Calibration b} {n : ℕ} {C τ : ℝ}
    (D : BindingReserveInputs.Data x p n C τ)

abbrev working (R : ℝ) (ready : Prop) (side : Bool) : Op x.H :=
  reserveWorking (OccupiedReserve.original D) R ready side

theorem working_mate (R : ℝ) (ready : Prop) (v : x.H.E) :
    x.θ.boundary.symmetry.mate (working D R ready true v) =
      working D R ready false (x.θ.boundary.symmetry.mate v) :=
  reserveWorking_mate (OccupiedReserve.original D) R ready v

end QG.Scalar.Binding.OccupiedWorking
