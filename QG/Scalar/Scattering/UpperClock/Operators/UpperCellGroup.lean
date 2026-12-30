import QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
import QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Consistent finite-count compressions of the canonical upper-cell action. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate ComplexOrder

namespace QG.Canonical.UpperClock
open ScalarModel LogMass RadialDelay RadialForms Recognition QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable {p : Packets x} {A : CollisionData} {full : Bool}
variable {width : ℕ → Option ℝ}

private def countP (x : Realized c) (n : ℕ) : Op x.H := x.F.number.P (Set.Iic (n : ℝ))

private def countCore (x : Realized c) (n : ℕ) : Submodule ℂ x.H.E :=
  (countP x n - 1).ker

private theorem mem_countCore (x : Realized c) (n : ℕ) (v : x.H.E) :
    v ∈ countCore x n ↔ finiteCount x n v := by
  change (countP x n - 1) v = 0 ↔ _
  simp [countP, finiteCount, sub_eq_zero]

private theorem finiteCount_mono {n N : ℕ} (hn : n ≤ N) {v : x.H.E} (hv : finiteCount x n v) :
    finiteCount x N v :=
  (finiteCount_iff N v).2 fun k hk => (finiteCount_iff n v).1 hv k (hn.trans_lt hk)

private theorem cell_num_commute (x : Realized c) (M : UpperMesh) (j n : ℕ) :
    Commute (cellProjection x M j) (countP x n) := by
  apply ContinuousLinearMap.ext
  intro v
  change cellProjection x M j (countP x n v) = countP x n (cellProjection x M j v)
  let S := Set.Iic (n : ℝ)
  have hcell := fock_energy_bounded_wave x.F (indBB (cellEvent_measurable c M j))
  have hcellP : x.F.energy.bounded (ind (cellEvent c M j)) = cellProjection x M j :=
    boundedInd x.F.energy (cellEvent_measurable c M j)
  apply wave_extensionality x.F
  intro k
  filter_upwards [hcell k (countP x n v), hcell k v,
    x.F.count S measurableSet_Iic k v, x.F.count S measurableSet_Iic k (cellProjection x M j v)]
    with z h₁ h₂ h₃ h₄
  rw [hcellP] at h₁ h₂
  change x.F.wave k (cellProjection x M j (countP x n v)) z =
    x.F.wave k (x.F.number.P S (cellProjection x M j v)) z
  rw [h₁, h₄, h₂]
  change x.F.wave k (countP x n v) z = _ at h₃
  rw [h₃]
  by_cases h : (k : ℝ) ∈ S <;> simp [h]

private def cellCountP (x : Realized c) (M : UpperMesh) (j n : ℕ) : Op x.H :=
  cellProjection x M j * countP x n

private theorem cellCountP_count (x : Realized c) (M : UpperMesh) (j n : ℕ) (v : x.H.E) :
    finiteCount x n (cellCountP x M j n v) := by
  have h : countP x n * countP x n = countP x n := by
    unfold countP
    rw [← x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic, Set.inter_self]
  exact cellProjection_count x M j n (congrArg (fun R : Op x.H => R v) h)

private theorem cellCountP_mem (x : Realized c) (M : UpperMesh) (j n : ℕ) (v : x.H.E) :
    cellCountP x M j n v ∈ collisionCoreSubmodule x :=
  ⟨n, c.mass * M.edge (j+1), cellProjection_boundedEnergy x M j (countP x n v),
    cellCountP_count x M j n v⟩

private theorem cellCountP_cell (x : Realized c) (M : UpperMesh) (j n : ℕ) (v : x.H.E) :
    cellProjection x M j (cellCountP x M j n v) = cellCountP x M j n v :=
  congrArg (fun R : Op x.H => R (countP x n v)) (cellProjection_idempotent x M j)

private theorem cellCountP_selfAdjoint (x : Realized c) (M : UpperMesh) (j n : ℕ) :
    IsSelfAdjoint (cellCountP x M j n) := by
  have hQ : IsSelfAdjoint (countP x n) := x.F.number.symm _ measurableSet_Iic
  change star (cellProjection x M j * countP x n) = _
  rw [star_mul, hQ.star_eq, (cellProjection_selfAdjoint x M j).star_eq]
  exact (cell_num_commute x M j n).eq.symm

private theorem cellCountP_contract (x : Realized c) (M : UpperMesh) (j n : ℕ) (v : x.H.E) :
    ‖cellCountP x M j n v‖ ≤ ‖v‖ :=
  ((fromSpectral x.F.energy).toEvents.contract (cellEvent_measurable c M j) (countP x n v)).trans
    ((fromSpectral x.F.number).toEvents.contract measurableSet_Iic v)

private def countCoreInput (x : Realized c) (M : UpperMesh) (j n : ℕ) :
    x.H.E →ₗ[ℂ] collisionCoreSubmodule x :=
  (cellCountP x M j n).toLinearMap.codRestrict _ (cellCountP_mem x M j n)

noncomputable def upperCellCountConstant (F : CellFrame.Data x M X) (T : Carrier x ϑ width)
    (j : ℕ) (hK : CollisionCellBound x M j) : ℝ :=
  ‖(compress d V F j).adjoint‖ * ‖cellRadial (M := M) T j‖ * hK.C * ‖compress d V F j‖ / 2

private theorem upperCellCountConstant_nonneg (F : CellFrame.Data x M X) (T : Carrier x ϑ width)
    (j : ℕ) (hK : CollisionCellBound x M j) : 0 ≤ upperCellCountConstant (d := d) (V := V) F T j hK := by
  unfold upperCellCountConstant
  positivity [hK.nonneg]

/-- The self-adjoint cutoff obtained from the skew upper action and the joint count/cell cut. -/
def upperCellCountCut (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    (N : ℕ) : Op x.H :=
  let C := upperCellCountConstant (d := d) (V := V) F T j hK
  let E := cellCountP x M j N
  let G := upperCellAction g F hc T j
  let Ecore := countCoreInput x M j N
  let L := (-Complex.I) • E.toLinearMap.comp (G.comp Ecore)
  L.mkContinuous (C * ((N : ℝ) + 1)) fun v => by
    have hG := upperCellAction_norm_le g F hc T j hK (Ecore v) N
      (cellCountP_count x M j N v) (cellCountP_cell x M j N v)
    have hC : 0 ≤ C * ((N : ℝ) + 1) :=
      mul_nonneg (upperCellCountConstant_nonneg F T j hK) (by positivity)
    change ‖(-Complex.I) • E (G (Ecore v))‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (cellCountP_contract x M j N (G (Ecore v))).trans
      (hG.trans (mul_le_mul_of_nonneg_left (cellCountP_contract x M j N v) hC))

private theorem upperCellCountCut_apply (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    (N : ℕ) (v : x.H.E) :
    upperCellCountCut g F hc T j hK N v = (-Complex.I) •
      cellCountP x M j N (upperCellAction g F hc T j (countCoreInput x M j N v)) := rfl

theorem upperCellCountCut_norm_le (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    (N : ℕ) :
    ‖upperCellCountCut g F hc T j hK N‖ ≤
      upperCellCountConstant (d := d) (V := V) F T j hK * ((N : ℝ) + 1) := by
  unfold upperCellCountCut
  apply LinearMap.mkContinuous_norm_le
  exact mul_nonneg (upperCellCountConstant_nonneg F T j hK) (by positivity)

theorem upperCellCountCut_selfAdjoint (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (N : ℕ) : IsSelfAdjoint (upperCellCountCut g F hc T j hK N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let E := cellCountP x M j N
  let G := upperCellAction g F hc T j
  let Eu := countCoreInput x M j N u
  let Ev := countCoreInput x M j N v
  have hE : E.adjoint = E := (cellCountP_selfAdjoint x M j N).star_eq
  have hL := ContinuousLinearMap.adjoint_inner_left E v (G Eu)
  have hR := ContinuousLinearMap.adjoint_inner_right E u (G Ev)
  rw [hE] at hL hR
  change ⟪(-Complex.I) • E (G Eu), v⟫_ℂ = ⟪u, (-Complex.I) • E (G Ev)⟫_ℂ
  change ⟪E (G Eu), v⟫_ℂ = ⟪G Eu, (Ev : x.H.E)⟫_ℂ at hL
  change ⟪u, E (G Ev)⟫_ℂ = ⟪(Eu : x.H.E), G Ev⟫_ℂ at hR
  rw [inner_smul_left, inner_smul_right, hR, hL,
    upperCellAction_skew_pair g F hc T hT j Ev Eu]
  simp [Complex.conj_I]
  rfl

private theorem upperCellCountCut_stable (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    {N n : ℕ} (hN : n + 1 ≤ N) {v : x.H.E} (hv : finiteCount x n v) :
    ∃ z : collisionCoreSubmodule x, (z : x.H.E) = cellProjection x M j v ∧
      finiteCount x (n+1) (upperCellAction g F hc T j z) ∧
      upperCellCountCut g F hc T j hK N v = (-Complex.I) • upperCellAction g F hc T j z := by
  let E := cellCountP x M j N
  let z := countCoreInput x M j N v
  let G := upperCellAction g F hc T j
  have hz : (z : x.H.E) = cellProjection x M j v := by
    change cellProjection x M j (countP x N v) = _
    rw [show countP x N v = v from finiteCount_mono (Nat.le_trans (Nat.le_succ n) hN) hv]
  have hzCount : finiteCount x n z := hz ▸ cellProjection_count x M j n hv
  have hCell : cellProjection x M j z = z := cellCountP_cell x M j N v
  have hG := upperCellAction_count g F hc T j hK z n hzCount hCell
  have hGN : countP x N (G z) = G z := finiteCount_mono hN hG
  have hGE : E (G z) = G z := by
    change cellProjection x M j (countP x N (G z)) = G z
    rw [hGN, upperCellAction_inCell g F hc T j z]
  refine ⟨z, hz, hG, ?_⟩
  rw [upperCellCountCut_apply]
  change (-Complex.I) • E (G z) = (-Complex.I) • G z
  rw [hGE]

/-- On input supported through count `n`, any two cutoffs including `n + 1` agree. -/
theorem upperCellCountCut_eq_of_succ_le (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) (hK : CollisionCellBound x M j)
    {N N' n : ℕ} (hN : n + 1 ≤ N) (hN' : n + 1 ≤ N') {v : x.H.E}
    (hv : finiteCount x n v) :
    upperCellCountCut g F hc T j hK N v = upperCellCountCut g F hc T j hK N' v := by
  obtain ⟨z, hz, _, h⟩ := upperCellCountCut_stable g F hc T j hK hN hv
  obtain ⟨z', hz', _, h'⟩ := upperCellCountCut_stable g F hc T j hK hN' hv
  rw [h, h', show z = z' from Subtype.ext (hz.trans hz'.symm)]

/-- The actual cell cutoffs satisfy the finite-count group's growth, symmetry,
one-step propagation and consistency assumptions. -/
def upperCellFiniteCountAction (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) : FiniteCount.Action x.H where
  core := countCore x
  mono := fun _ _ hn _ hv => (mem_countCore x _ _).2 (finiteCount_mono hn ((mem_countCore x _ _).1 hv))
  dense := (dense_collisionCore x).mono fun v hv => by
    obtain ⟨n, _, _, hCount⟩ := hv
    exact Set.mem_iUnion.mpr ⟨n, (mem_countCore x n v).2 hCount⟩
  compression := upperCellCountCut g F hc T j hK
  selfAdjoint := upperCellCountCut_selfAdjoint g F hc T hT j hK
  C := 1 + upperCellCountConstant (d := d) (V := V) F T j hK
  C_pos := by linarith [upperCellCountConstant_nonneg (d := d) (V := V) F T j hK]
  norm_le := fun N => (upperCellCountCut_norm_le g F hc T j hK N).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  propagate := by
    intro N n v hN hv
    obtain ⟨z, _, hz, h⟩ := upperCellCountCut_stable g F hc T j hK hN ((mem_countCore x n v).1 hv)
    apply (mem_countCore x (n+1) _).2
    rw [h]
    change countP x (n+1) ((-Complex.I) • upperCellAction g F hc T j z) = _
    change countP x (n+1) (upperCellAction g F hc T j z) = _ at hz
    rw [map_smul, hz]
  consistent := by
    intro N n v hN hv
    exact upperCellCountCut_eq_of_succ_le g F hc T j hK hN le_rfl ((mem_countCore x n v).1 hv)

/-- The finite-cell unitary group has the canonical upper row on cell-supported core vectors. -/
theorem upperCellGroup_hasDerivAt (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (v : collisionCoreSubmodule x) (n : ℕ)
    (hv : finiteCount x n v) (hcell : cellProjection x M j v = v) :
    HasDerivAt (fun t => (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t v)
      (upperCellAction g F hc T j v) 0 := by
  let G := upperCellFiniteCountAction g F hc T hT j hK
  have h := G.unitaryGroup_hasDerivAt_zero (v := (v : x.H.E)) (n := n) ((mem_countCore x n v).2 hv)
  obtain ⟨z, hz, _, he⟩ :=
    upperCellCountCut_stable g F hc T j hK (le_rfl : n+1 ≤ n+1) hv
  have hev : z = v := Subtype.ext (hz.trans hcell)
  change HasDerivAt (fun t => G.unitaryGroup t v)
    (Complex.I • upperCellCountCut g F hc T j hK (n+1) v) 0 at h
  rw [he, hev, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h
  exact h

/-- The upper-cell action depends only on the component of its input in that cell. -/
theorem upperCellAction_project_input (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (u z : collisionCoreSubmodule x) (hz : (z : x.H.E) = cellProjection x M j u) :
    upperCellAction g F hc T j z = upperCellAction g F hc T j u := by
  let G := upperCellAction g F hc T j
  let P := cellProjection x M j
  have hP : P.adjoint = P := (cellProjection_selfAdjoint x M j).star_eq
  have he : (fun v : x.H.E => ⟪v, G z⟫_ℂ) = fun v => ⟪v, G u⟫_ℂ := by
    refine Continuous.ext_on (dense_collisionCore x) (by fun_prop) (by fun_prop) ?_
    intro v hv
    let w : collisionCoreSubmodule x := ⟨v, hv⟩
    change ⟪(w : x.H.E), G z⟫_ℂ = ⟪(w : x.H.E), G u⟫_ℂ
    have hmove := ContinuousLinearMap.adjoint_inner_right P (G w) (u : x.H.E)
    rw [hP, upperCellAction_inCell g F hc T j w] at hmove
    rw [upperCellAction_skew_pair g F hc T hT j z w, upperCellAction_skew_pair g F hc T hT j u w,
      hz, hmove]
  exact ext_inner_left ℂ (congrFun he)

/-- The finite-cell unitary derivative gives the exact upper form row for arbitrary collision-core tests. -/
theorem upperCellGroup_derivative_entry (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (u v : collisionCoreSubmodule x) :
    ∃ y, HasDerivAt (fun t => (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t u) y 0 ∧
      totalEntry x (cellRadial (M := M) T j) (compress d V F j u) (compress d V F j v)
        ⟪(v : x.H.E), y⟫_ℂ := by
  obtain ⟨n, _, _, hn⟩ := u.property
  let G := upperCellFiniteCountAction g F hc T hT j hK
  have h := G.unitaryGroup_hasDerivAt_zero (v := (u : x.H.E)) (n := n) ((mem_countCore x n u).2 hn)
  obtain ⟨z, hz, _, he⟩ :=
    upperCellCountCut_stable g F hc T j hK (le_rfl : n+1 ≤ n+1) hn
  change HasDerivAt (fun t => G.unitaryGroup t u)
    (Complex.I • upperCellCountCut g F hc T j hK (n+1) u) 0 at h
  rw [he, upperCellAction_project_input g F hc T hT j u z hz,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h
  exact ⟨upperCellAction g F hc T j u, h, upperCellAction_totalEntry g F hc T j u v⟩

private theorem cellCountP_right (x : Realized c) (M : UpperMesh) (j n : ℕ) :
    cellCountP x M j n * cellProjection x M j = cellCountP x M j n := by
  rw [cellCountP, mul_assoc, (cell_num_commute x M j n).symm.eq, ← mul_assoc, cellProjection_idempotent]

private theorem upperCellCountCut_right (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width)
    (j : ℕ) (hK : CollisionCellBound x M j) (N : ℕ) :
    upperCellCountCut g F hc T j hK N * cellProjection x M j = upperCellCountCut g F hc T j hK N := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : countCoreInput x M j N (cellProjection x M j v) = countCoreInput x M j N v :=
    Subtype.ext (congrArg (fun S : Op x.H => S v) (cellCountP_right x M j N))
  change upperCellCountCut g F hc T j hK N (cellProjection x M j v) = _
  rw [upperCellCountCut_apply, upperCellCountCut_apply, hv]

private theorem upperCellCountCut_left (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width)
    (j : ℕ) (hK : CollisionCellBound x M j) (N : ℕ) :
    cellProjection x M j * upperCellCountCut g F hc T j hK N = upperCellCountCut g F hc T j hK N := by
  apply ContinuousLinearMap.ext
  intro v
  change cellProjection x M j (upperCellCountCut g F hc T j hK N v) = _
  rw [upperCellCountCut_apply, map_smul, cellCountP_cell]

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

/-- The constructed cell group commutes with the physical energy-cell projection. -/
theorem upperCellGroup_commutes_cell (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (t : ℝ) :
    Commute (unitaryOp ((upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t))
      (cellProjection x M j) := by
  let G := upperCellFiniteCountAction g F hc T hT j hK
  let P := cellProjection x M j
  apply ContinuousLinearMap.ext
  intro v
  change G.unitaryGroup t (P v) = P (G.unitaryGroup t v)
  apply tendsto_nhds_unique (G.unitaryGroup_tendsto t (P v))
  apply ((P.continuous.tendsto _).comp (G.unitaryGroup_tendsto t v)).congr
  intro N
  have h : Commute (G.compression N) P :=
    (upperCellCountCut_right g F hc T j hK N).trans (upperCellCountCut_left g F hc T j hK N).symm
  have he : Commute (G.evolve N t) P := ((h.smul_left Complex.I).smul_left t).exp_left
  exact (congrArg (fun S : Op x.H => S v) he.eq).symm

/-- The constructed cell group is the identity on its physical cell complement. -/
theorem upperCellGroup_fixes_complement (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (t : ℝ) (v : x.H.E) :
    (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t ((1 - cellProjection x M j) v) =
      (1 - cellProjection x M j) v := by
  let G := upperCellFiniteCountAction g F hc T hT j hK
  let P := cellProjection x M j
  let R := (1 : Op x.H) - P
  change G.unitaryGroup t (R v) = R v
  apply tendsto_nhds_unique (G.unitaryGroup_tendsto t (R v))
  apply tendsto_const_nhds.congr
  intro N
  have hX : G.compression N * R = 0 := by
    unfold R
    rw [mul_sub, mul_one, show G.compression N * P = G.compression N from
      upperCellCountCut_right g F hc T j hK N, sub_self]
  have h : SemiconjBy R (0 : Op x.H) (t • (Complex.I • G.compression N)) := by
    unfold SemiconjBy
    rw [mul_zero, smul_mul_assoc, smul_mul_assoc, hX, smul_zero, smul_zero]
  have he := h.exp_right
  rw [SemiconjBy, NormedSpace.exp_zero, mul_one] at he
  change R v = G.evolve N t (R v)
  exact congrArg (fun S : Op x.H => S v) he

private theorem upperCellCountCut_protected_zero (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width)
    (j : ℕ) (hK : CollisionCellBound x M j) (N : ℕ)
    (hR : (protectedSpace V F j) * (protectedSpace V F j) = protectedSpace V F j) :
    upperCellCountCut g F hc T j hK N * protectedSpace V F j = 0 := by
  let P := cellProjection x M j
  let R := protectedSpace V F j
  let Np := countP x N
  let E := cellCountP x M j N
  have hRP : Commute R P := (protectedSpace_cell_right F j).trans (protectedSpace_cell_left F j).symm
  have hRQ : Commute R Np := (hc j _ measurableSet_Iic).1
  have hRE : Commute R E := hRP.mul_right hRQ
  have hDR : compress d V F j * R = 0 := by
    have hzero : (1 - R) * R = 0 := by
      change (1 - protectedSpace V F j) * protectedSpace V F j = 0
      rw [sub_mul, one_mul, hR, sub_self]
    change (1 - LI x d j) * (1 - R) * R = 0
    rw [mul_assoc, hzero, mul_zero]
  apply ContinuousLinearMap.ext
  intro v
  change upperCellCountCut g F hc T j hK N (R v) = 0
  rw [upperCellCountCut_apply]
  let z := countCoreInput x M j N (R v)
  have hz : (z : x.H.E) = R (E v) := congrArg (fun S : Op x.H => S v) hRE.symm.eq
  have hzero : compress d V F j z = 0 := by
    rw [hz]
    exact congrArg (fun S : Op x.H => S (E v)) hDR
  rw [upperCellAction_zero_of_compress g F hc T j z hzero, map_zero, smul_zero]

/-- The whole protected projection is fixed, including the four-leg and large-count reserve lanes. -/
theorem upperCellGroup_fixes_protected (g : GeneratorLaw p A full) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op)
    (j : ℕ) (hK : CollisionCellBound x M j) (t : ℝ) (v : x.H.E)
    (hR : (protectedSpace V F j) * (protectedSpace V F j) = protectedSpace V F j) :
    (upperCellFiniteCountAction g F hc T hT j hK).unitaryGroup t (protectedSpace V F j v) =
      protectedSpace V F j v := by
  let G := upperCellFiniteCountAction g F hc T hT j hK
  let R := protectedSpace V F j
  change G.unitaryGroup t (R v) = R v
  apply tendsto_nhds_unique (G.unitaryGroup_tendsto t (R v))
  apply tendsto_const_nhds.congr
  intro N
  have hX : G.compression N * R = 0 := upperCellCountCut_protected_zero g F hc T j hK N hR
  have h : SemiconjBy R (0 : Op x.H) (t • (Complex.I • G.compression N)) := by
    unfold SemiconjBy
    rw [mul_zero, smul_mul_assoc, smul_mul_assoc, hX, smul_zero, smul_zero]
  have he := h.exp_right
  rw [SemiconjBy, NormedSpace.exp_zero, mul_one] at he
  change R v = G.evolve N t (R v)
  exact congrArg (fun S : Op x.H => S v) he

end QG.Canonical.UpperClock
