import QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint
import QG.Spectral.Calculus

/-! Exact two-sided upper-cell entries on the finite-count bounded-energy core. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel RadialDelay RadialForms LogMass Recognition QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable {p : Packets x} {A : CollisionData} {full : Bool}
variable {width : ℕ → Option ℝ}

def cellRadial (T : Carrier x ϑ width) (j : ℕ) : Op x.H :=
  cellProjection x M j * T.op * cellProjection x M j

theorem cellRadial_finiteCount (T : Carrier x ϑ width) (j n : ℕ) {v : x.H.E}
    (hv : finiteCount x n v) : finiteCount x n (cellRadial (M := M) T j v) := by
  exact cellProjection_count x M j n (carrier_finiteCount T n (cellProjection_count x M j n hv))

theorem cellRadial_boundedEnergy (T : Carrier x ϑ width) (j : ℕ) (v : x.H.E) :
    boundedEnergy x (c.mass * M.edge (j+1)) (cellRadial (M := M) T j v) :=
  cellProjection_boundedEnergy x M j (T.op (cellProjection x M j v))

theorem cellRadial_commutes_with_cell (T : Carrier x ϑ width) (j : ℕ) :
    Commute (cellRadial (M := M) T j) (cellProjection x M j) := by
  unfold cellRadial
  change (_ * _ * cellProjection x M j) * cellProjection x M j =
    cellProjection x M j * (cellProjection x M j * _ * cellProjection x M j)
  simp only [← mul_assoc, cellProjection_idempotent]
  rw [mul_assoc (_ * _), cellProjection_idempotent]

theorem cellRadial_skew (T : Carrier x ϑ width) (j : ℕ) (hT : star T.op = -T.op) :
    star (cellRadial (M := M) T j) = -cellRadial (M := M) T j := by
  simp only [cellRadial, star_mul, (cellProjection_selfAdjoint x M j).star_eq, hT,
    neg_mul, mul_neg, mul_assoc]

theorem compress_collisionCore (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (j : ℕ) {v : x.H.E} (hv : v ∈ collisionCore x) :
    compress d V F j v ∈ collisionCore x := by
  obtain ⟨n, D, hE, hn⟩ := hv
  exact ⟨n, max D (c.mass * M.edge (j+1)), compress_boundedEnergy F j hE,
    compress_finiteCount F hc j n hn⟩

theorem cellRadial_collisionCore (T : Carrier x ϑ width) (j : ℕ) {v : x.H.E}
    (hv : v ∈ collisionCore x) : cellRadial (M := M) T j v ∈ collisionCore x := by
  obtain ⟨n, _, _, hn⟩ := hv
  exact ⟨n, c.mass * M.edge (j+1), cellRadial_boundedEnergy T j v, cellRadial_finiteCount T j n hn⟩

private def columnDomain (g : GeneratorLaw p A full) (S : Op x.H)
    (hS : ∀ v ∈ collisionCore x, S v ∈ collisionCore x) :
    collisionCoreSubmodule x →ₗ[ℂ] x.K.operator.domain :=
  (S.toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
    (fun v => g.1 (hS v v.property))

private def collisionColumn (g : GeneratorLaw p A full) (S : Op x.H)
    (hS : ∀ v ∈ collisionCore x, S v ∈ collisionCore x) :
    collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  x.K.operator.toFun.comp (columnDomain g S hS)

private theorem collisionColumn_graph (g : GeneratorLaw p A full) (S : Op x.H)
    (hS : ∀ v ∈ collisionCore x, S v ∈ collisionCore x) (u : collisionCoreSubmodule x) :
    Graph x.K.operator (S u) (collisionColumn g S hS u) :=
  ⟨(columnDomain g S hS u).property, rfl⟩

/-- The canonical two-sided generator evaluated on the common collision core. -/
def upperCellAction (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) :
    collisionCoreSubmodule x →ₗ[ℂ] x.H.E :=
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  let K₁ := collisionColumn g D (fun _ h => compress_collisionCore F hc j h)
  let K₂ := collisionColumn g (B * D)
    (fun _ h => cellRadial_collisionCore (M := M) T j (compress_collisionCore F hc j h))
  (-(1 / 4 : ℂ)) • D.adjoint.toLinearMap.comp (B.toLinearMap.comp K₁ + K₂)

/-- No domain of the collision generator is imposed on untested vectors. Both
operator terms are evaluated on the given common core and reproduce the exact upper entry. -/
theorem upperCellAction_totalEntry (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ)
    (u v : collisionCoreSubmodule x) :
    totalEntry x (cellRadial (M := M) T j) (compress d V F j u) (compress d V F j v)
      ⟪(v : x.H.E), upperCellAction g F hc T j u⟫_ℂ := by
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  let hD (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore F hc j hw
  let hBD (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) T j (hD w hw)
  let K₁ := collisionColumn g D hD
  let K₂ := collisionColumn g (B * D) hBD
  have hsym := realSymmetric x.K measurable_id (columnDomain g D hD v) (columnDomain g (B * D) hBD u)
  change ⟪K₁ v, B (D u)⟫_ℂ = ⟪D v, K₂ u⟫_ℂ at hsym
  refine ⟨K₁ u, K₁ v, collisionColumn_graph g D hD u, collisionColumn_graph g D hD v, ?_⟩
  change ⟪(v : x.H.E), (-(1 / 4 : ℂ)) • D.adjoint (B (K₁ u) + K₂ u)⟫_ℂ =
    -(⟪D v, B (K₁ u)⟫_ℂ + ⟪K₁ v, B (D u)⟫_ℂ) / 4
  rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right, hsym]
  ring

private theorem adjoint_commute_of_projection {D P : Op x.H} (h : Commute D P) (hP : IsSelfAdjoint P) :
    Commute D.adjoint P := by
  have hst := congrArg star h.eq
  rw [star_mul, star_mul, hP.star_eq] at hst
  exact hst.symm

private theorem cellRadial_cell_left (T : Carrier x ϑ width) (j : ℕ) (v : x.H.E) :
    cellProjection x M j (cellRadial (M := M) T j v) = cellRadial (M := M) T j v := by
  have hP := cellProjection_idempotent x M j
  let P := cellProjection x M j
  have h : P * (P * T.op * P) = P * T.op * P := by
    rw [← mul_assoc, ← mul_assoc, hP]
  exact congrArg (fun S : Op x.H => S v) h

private theorem generator_cell_graph (g : GeneratorLaw p A full) (j : ℕ) {v w : x.H.E}
    (h : Graph x.K.operator v w) :
    Graph x.K.operator (cellProjection x M j v) (cellProjection x M j w) := by
  change Graph x.K.operator (x.F.energy.P (cellEvent c M j) v) (x.F.energy.P (cellEvent c M j) w)
  rw [x.F.totalEnergy _ (cellEvent_measurable c M j)]
  exact generator_charge g (measurable_fst (cellEvent_measurable c M j)) h

/-- The concrete upper action takes values in its cell. -/
theorem upperCellAction_inCell (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (u : collisionCoreSubmodule x) :
    cellProjection x M j (upperCellAction g F hc T j u) = upperCellAction g F hc T j u := by
  let D := compress d V F j
  let P := cellProjection x M j
  let B := cellRadial (M := M) T j
  let hD (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore F hc j hw
  let hBD (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) T j (hD w hw)
  let K₁ := collisionColumn g D hD
  let K₂ := collisionColumn g (B * D) hBD
  have hK₂ := collisionColumn_graph g (B * D) hBD u
  have hKP := generator_cell_graph (M := M) g j hK₂
  change Graph x.K.operator (P (B (D u))) (P (K₂ u)) at hKP
  rw [cellRadial_cell_left T j] at hKP
  have h₂ : P (K₂ u) = K₂ u := QG.Spectral.graphUnique hKP hK₂
  have h₁ : P (B (K₁ u)) = B (K₁ u) := cellRadial_cell_left T j _
  have he (v : x.H.E) : P (D.adjoint v) = D.adjoint (P v) :=
    congrArg (fun S : Op x.H => S v)
      (adjoint_commute_of_projection (compress_cell_commute (d := d) (V := V) F j)
        (cellProjection_selfAdjoint x M j)).symm.eq
  change P ((-(1 / 4 : ℂ)) • D.adjoint (B (K₁ u) + K₂ u)) =
    (-(1 / 4 : ℂ)) • D.adjoint (B (K₁ u) + K₂ u)
  rw [map_smul, he, map_add P, h₁, h₂]

private theorem compress_adjoint_finiteCount (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (j n : ℕ) {v : x.H.E} (hv : finiteCount x n v) :
    finiteCount x n ((compress d V F j).adjoint v) := by
  let Q := x.F.number.P (Set.Iic (n : ℝ))
  obtain ⟨hP, hL⟩ := hc j _ measurableSet_Iic
  have h : Commute (compress d V F j) Q :=
    ((Commute.one_left Q).sub_left hL).mul_left ((Commute.one_left Q).sub_left hP)
  have he := congrArg (fun S : Op x.H => S v)
    (adjoint_commute_of_projection h (x.F.number.symm _ measurableSet_Iic)).symm.eq
  change Q ((compress d V F j).adjoint v) = (compress d V F j).adjoint (Q v) at he
  rwa [show Q v = v from hv] at he

/-- The count bound needed from the collision generator on a fixed upper energy cell. -/
structure CollisionCellBound (x : Realized c) (M : UpperMesh) (j : ℕ) where
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ n {v w}, finiteCount x n v → boundedEnergy x (c.mass * M.edge (j+1)) v →
    Graph x.K.operator v w → finiteCount x (n+1) w ∧ ‖w‖ ≤ C * ((n : ℝ) + 1) * ‖v‖

/-- On a finite-count vector, the canonical cell action raises the count bound by at most one. -/
theorem upperCellAction_count (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    (u : collisionCoreSubmodule x) (n : ℕ) (hu : finiteCount x n u)
    (hcell : cellProjection x M j u = u) : finiteCount x (n+1) (upperCellAction g F hc T j u) := by
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  let hD (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore F hc j hw
  let hBD (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) T j (hD w hw)
  let K₁ := collisionColumn g D hD
  let K₂ := collisionColumn g (B * D) hBD
  have hDc : finiteCount x n (D u) := compress_finiteCount F hc j n hu
  have hDE : boundedEnergy x (c.mass * M.edge (j+1)) (D u) := by
    have h := cellProjection_boundedEnergy x M j (D u)
    rwa [compress_cell_fixed (d := d) (V := V) F j hcell] at h
  have h₁ : finiteCount x (n+1) (B (K₁ u)) :=
    cellRadial_finiteCount T j (n+1) (hK.bound n hDc hDE (collisionColumn_graph g D hD u)).1
  have h₂ : finiteCount x (n+1) (K₂ u) :=
    (hK.bound n (cellRadial_finiteCount T j n hDc) (cellRadial_boundedEnergy T j (D u))
      (collisionColumn_graph g (B * D) hBD u)).1
  let Q := x.F.number.P (Set.Iic ((n+1 : ℕ) : ℝ))
  have hsum : finiteCount x (n+1) (B (K₁ u) + K₂ u) := by
    change Q (B (K₁ u) + K₂ u) = _
    rw [map_add, h₁, h₂]
  have hDA := compress_adjoint_finiteCount F hc j (n+1) hsum
  change Q ((-(1/4 : ℂ)) • D.adjoint (B (K₁ u) + K₂ u)) = _
  rw [map_smul, hDA]
  rfl

/-- The upper action is skew on the common core for every skew total radial carrier. -/
theorem upperCellAction_skew_pair (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), upperCellAction g F hc T j u⟫_ℂ =
      -⟪upperCellAction g F hc T j v, (u : x.H.E)⟫_ℂ := by
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  let G := upperCellAction g F hc T j
  obtain ⟨Ku, Kv, hu, hv, huv⟩ := upperCellAction_totalEntry g F hc T j u v
  obtain ⟨Kv', Ku', hv', hu', hvu⟩ := upperCellAction_totalEntry g F hc T j v u
  rw [← QG.Spectral.graphUnique hu hu', ← QG.Spectral.graphUnique hv hv'] at hvu
  change ⟪(v : x.H.E), G u⟫_ℂ = -(⟪D v, B Ku⟫_ℂ + ⟪Kv, B (D u)⟫_ℂ) / 4 at huv
  change ⟪(u : x.H.E), G v⟫_ℂ = -(⟪D u, B Kv⟫_ℂ + ⟪Ku, B (D v)⟫_ℂ) / 4 at hvu
  have hB : B.adjoint = -B := cellRadial_skew T j hT
  have hflip (a b : x.H.E) : ⟪B a, b⟫_ℂ = -⟪a, B b⟫_ℂ := by
    have h := ContinuousLinearMap.adjoint_inner_left B b a
    rwa [hB, neg_apply, inner_neg_left, neg_eq_iff_eq_neg] at h
  have hconj : ⟪G v, (u : x.H.E)⟫_ℂ = -(⟪B Kv, D u⟫_ℂ + ⟪B (D v), Ku⟫_ℂ) / 4 := by
    rw [← inner_conj_symm (𝕜 := ℂ) (G v) (u : x.H.E), hvu]
    simp only [map_div₀, map_neg, map_add, map_ofNat, inner_conj_symm]
  change ⟪(v : x.H.E), G u⟫_ℂ = -⟪G v, (u : x.H.E)⟫_ℂ
  rw [huv, hconj, hflip, hflip]
  ring

/-- A cell action has the linear count bound required by the finite-count group. -/
theorem upperCellAction_norm_le (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    (u : collisionCoreSubmodule x) (n : ℕ) (hu : finiteCount x n u)
    (hcell : cellProjection x M j u = u) :
    ‖upperCellAction g F hc T j u‖ ≤
      (‖(compress d V F j).adjoint‖ * ‖cellRadial (M := M) T j‖ * hK.C * ‖compress d V F j‖ / 2) *
        ((n : ℝ) + 1) * ‖(u : x.H.E)‖ := by
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  let hD (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore F hc j hw
  let hBD (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) T j (hD w hw)
  let K₁ := collisionColumn g D hD
  let K₂ := collisionColumn g (B * D) hBD
  let C := hK.C * ((n : ℝ) + 1)
  have hC : 0 ≤ C := mul_nonneg hK.nonneg (by positivity)
  have hDc : finiteCount x n (D u) := compress_finiteCount F hc j n hu
  have hDE : boundedEnergy x (c.mass * M.edge (j+1)) (D u) := by
    have h := cellProjection_boundedEnergy x M j (D u)
    rwa [compress_cell_fixed (d := d) (V := V) F j hcell] at h
  have h₁ := (hK.bound n hDc hDE (collisionColumn_graph g D hD u)).2
  have h₂ := (hK.bound n (cellRadial_finiteCount T j n hDc) (cellRadial_boundedEnergy T j (D u))
      (collisionColumn_graph g (B * D) hBD u)).2
  have hb₁ : ‖B (K₁ u)‖ ≤ ‖B‖ * (C * (‖D‖ * ‖(u : x.H.E)‖)) :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left (D.le_opNorm _) hC)) (norm_nonneg _))
  have hb₂ : ‖K₂ u‖ ≤ C * (‖B‖ * (‖D‖ * ‖(u : x.H.E)‖)) :=
    h₂.trans (mul_le_mul_of_nonneg_left
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _))) hC)
  change ‖(-(1/4 : ℂ)) • D.adjoint (B (K₁ u) + K₂ u)‖ ≤
    (‖D.adjoint‖ * ‖B‖ * hK.C * ‖D‖ / 2) * ((n : ℝ) + 1) * ‖(u : x.H.E)‖
  rw [norm_smul, norm_neg, norm_div, norm_one]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ (1/4) * (‖D.adjoint‖ *
        (‖B‖ * (C * (‖D‖ * ‖(u : x.H.E)‖)) + C * (‖B‖ * (‖D‖ * ‖(u : x.H.E)‖)))) :=
      mul_le_mul_of_nonneg_left ((D.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add hb₁ hb₂)) (norm_nonneg _))) (by norm_num)
    _ = _ := by unfold C; ring

/-- The two-sided upper action vanishes when its inner compression vanishes. -/
theorem upperCellAction_zero_of_compress (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ)
    (u : collisionCoreSubmodule x) (hu : compress d V F j u = 0) :
    upperCellAction g F hc T j u = 0 := by
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  let hD (w : x.H.E) (hw : w ∈ collisionCore x) := compress_collisionCore F hc j hw
  let hBD (w : x.H.E) (hw : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) T j (hD w hw)
  let K₁ := collisionColumn g D hD
  let K₂ := collisionColumn g (B * D) hBD
  have hzero : Graph x.K.operator 0 0 := ⟨x.K.operator.domain.zero_mem, x.K.operator.map_zero⟩
  have h₁ : K₁ u = 0 := by
    have h := collisionColumn_graph g D hD u
    change Graph x.K.operator (compress d V F j u) (K₁ u) at h
    rw [hu] at h
    exact QG.Spectral.graphUnique h hzero
  have h₂ : K₂ u = 0 := by
    have h := collisionColumn_graph g (B * D) hBD u
    change Graph x.K.operator (B (compress d V F j u)) (K₂ u) at h
    rw [hu, map_zero] at h
    exact QG.Spectral.graphUnique h hzero
  change (-(1/4 : ℂ)) • D.adjoint (B (K₁ u) + K₂ u) = 0
  simp [h₁, h₂]

end QG.Canonical.UpperClock
