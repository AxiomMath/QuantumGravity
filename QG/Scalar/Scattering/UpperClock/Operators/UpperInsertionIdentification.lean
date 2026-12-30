import QG.Scalar.Scattering.PairComparison.PairGenerator
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroupLimit
import QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionEnds

/-! The canonical upper flow restricts to the constructed finite-count groups. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition LogMass RadialDelay RadialGroup RadialForms QG.Scalar.Scattering

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {d : Design c M} {V : CellReserve.Data x M ϑ}
variable {p : Packets x} {A : CollisionData} {full : Bool}

private theorem totalEntry_unique {T : Op x.H} {u v : x.H.E} {a b : ℂ}
    (ha : totalEntry x T u v a) (hb : totalEntry x T u v b) : a = b := by
  obtain ⟨a₁, a₂, h₁, h₂, rfl⟩ := ha
  obtain ⟨b₁, b₂, h₁', h₂', rfl⟩ := hb
  rw [QG.Spectral.graphUnique h₁ h₁', QG.Spectral.graphUnique h₂ h₂']

private theorem cellProjection_other (i j : ℕ) (hij : i ≠ j) (v : x.H.E) :
    cellProjection x M i (cellProjection x M j v) = 0 := by
  have h := disjoint_iff_inter_eq_empty.mp (cellEvent_pairwiseDisjoint c M hij)
  change (x.F.energy.P (cellEvent c M i) * x.F.energy.P (cellEvent c M j)) v = 0
  rw [← x.F.energy.inter _ _ (cellEvent_measurable c M i) (cellEvent_measurable c M j), h]
  have hzero := x.F.energy.mass v (∅ : Set ℝ) MeasurableSet.empty
  rw [measureReal_empty] at hzero
  exact norm_eq_zero.mp (by nlinarith [hzero])

theorem upperDerivative_cell (g : GeneratorLaw p A full) (R : Data d V)
    (j : ℕ) (u : collisionCoreSubmodule x) {y : x.H.E}
    (hy : HasDerivAt (fun t => R.insert.run t u) y 0) :
    cellProjection x M j y =
      upperCellAction g R.frame (compressionCount_of_data R) R.total j u := by
  let P := cellProjection x M j
  let G (i : ℕ) := upperCellAction g R.frame (compressionCount_of_data R) R.total i
  have hp : P.adjoint = P := (cellProjection_selfAdjoint x M j).star_eq
  have hass (v : x.H.E) (hv : v ∈ collisionCore x) :
      ⟪v, P y⟫_ℂ = ⟪v, G j u⟫_ℂ := by
    obtain ⟨n, D, huD, huN⟩ := u.property
    obtain ⟨m, _, _, hm⟩ := hv
    let E := c.mass * M.edge (j+1)
    let w : collisionCoreSubmodule x :=
      ⟨P v, m, E, cellProjection_boundedEnergy x M j v, cellProjection_count x M j m hm⟩
    obtain ⟨row, hsum, hrow⟩ := R.compression (max n m) (max D E) u w y
      (boundedEnergy_mono (le_max_left D E) huD)
      (boundedEnergy_mono (le_max_right D E) (cellProjection_boundedEnergy x M j v))
      (finiteCount_mono (le_max_left n m) huN)
      (finiteCount_mono (le_max_right n m) (cellProjection_count x M j m hm)) hy
    have he (i : ℕ) : row i = ⟪(w : x.H.E), G i u⟫_ℂ :=
      totalEntry_unique (hrow i)
        (upperCellAction_totalEntry g R.frame (compressionCount_of_data R) R.total i u w)
    have hzero (i : ℕ) (hi : i ≠ j) : row i = 0 := by
      rw [he]
      change ⟪P v, G i u⟫_ℂ = 0
      have hP' := (cellProjection_selfAdjoint x M i).star_eq
      have hu := upperCellAction_inCell g R.frame (compressionCount_of_data R) R.total i u
      have hm := ContinuousLinearMap.adjoint_inner_right (cellProjection x M i) (P v) (G i u)
      change (cellProjection x M i).adjoint = _ at hP'
      rw [hP', hu, cellProjection_other i j hi, inner_zero_left] at hm
      exact hm
    have hsingle : ⟪(w : x.H.E), y⟫_ℂ = row j := hsum.unique (hasSum_single j hzero)
    have hmove (z : x.H.E) : ⟪v, P z⟫_ℂ = ⟪P v, z⟫_ℂ := by
      simpa only [hp] using ContinuousLinearMap.adjoint_inner_right P v z
    rw [hmove]
    change ⟪(w : x.H.E), y⟫_ℂ = _
    rw [hsingle, he]
    change ⟪P v, G j u⟫_ℂ = _
    rw [← hmove, upperCellAction_inCell g R.frame (compressionCount_of_data R) R.total j u]
  exact ext_inner_left ℂ (congrFun (Continuous.ext_on (dense_collisionCore x)
    (by fun_prop : Continuous fun v => ⟪v, P y⟫_ℂ)
    (by fun_prop : Continuous fun v => ⟪v, G j u⟫_ℂ) hass))

/-- The full graph derivative on a cell-supported core vector is its
single physical upper form row. -/
theorem upperDerivative_on_cell (g : GeneratorLaw p A full) (R : Data d V)
    (j : ℕ) (u : collisionCoreSubmodule x) {y : x.H.E}
    (hu : cellProjection x M j u = u)
    (hy : HasDerivAt (fun t => R.insert.run t u) y 0) :
    y = upperCellAction g R.frame (compressionCount_of_data R) R.total j u := by
  let G (i : ℕ) := upperCellAction g R.frame (compressionCount_of_data R) R.total i
  have hG (i : ℕ) (hi : i ≠ j) : G i u = 0 := by
    have ho : cellProjection x M i u = 0 := by
      conv_lhs => rw [← hu]
      exact cellProjection_other (x := x) (M := M) i j hi (u : x.H.E)
    have h := upperCellAction_project_input g R.frame (compressionCount_of_data R) R.total
      (carrier_star_eq_neg R.total) i u 0 (by simpa only [Submodule.coe_zero] using ho.symm)
    exact h.symm.trans (map_zero _)
  apply ext_inner_left ℂ
  apply congrFun
  apply Continuous.ext_on (dense_collisionCore x)
    (by fun_prop : Continuous fun v => ⟪v, y⟫_ℂ)
    (by fun_prop : Continuous fun v => ⟪v, G j u⟫_ℂ)
  intro w hw
  obtain ⟨n, D, hDu, hnu⟩ := u.property
  let z : collisionCoreSubmodule x := ⟨w, hw⟩
  obtain ⟨m, E, hEw, hmw⟩ := hw
  obtain ⟨row, hsum, hrow⟩ := R.compression (max n m) (max D E) u w y
    (boundedEnergy_mono (le_max_left D E) hDu)
    (boundedEnergy_mono (le_max_right D E) hEw)
    (finiteCount_mono (le_max_left n m) hnu)
    (finiteCount_mono (le_max_right n m) hmw) hy
  have he (i : ℕ) : row i = ⟪w, G i u⟫_ℂ :=
    totalEntry_unique (hrow i)
      (upperCellAction_totalEntry g R.frame (compressionCount_of_data R) R.total i u z)
  exact (hsum.unique (hasSum_single j fun i hi => by rw [he, hG i hi, inner_zero_right])).trans (he j)

/-- Every cell reduces the canonical insertion group at every group time.
The closed graph argument uses the actual infinite-occupation generator. -/
theorem Data.insert_commutes_cell_all (g : GeneratorLaw p A full) (R : Data d V)
    (j : ℕ) (s : ℝ) (v : x.H.E) :
    cellProjection x M j (R.insert.run s v) = R.insert.run s (cellProjection x M j v) := by
  let P := cellProjection x M j
  obtain ⟨S, hS⟩ := Boson.stone_exists R.insert.run (fun r t v => (R.insert.group r t v).symm)
    R.insert.continuous
  have hcore (u : collisionCoreSubmodule x) {y : x.H.E}
      (hy : HasDerivAt (fun t => R.insert.run t u) y 0) :
      HasDerivAt (fun t => R.insert.run t (P u)) (P y) 0 := by
    obtain ⟨n, _, _, hn⟩ := u.property
    let z : collisionCoreSubmodule x := ⟨P u, n, c.mass * M.edge (j+1),
      cellProjection_boundedEnergy x M j u, cellProjection_count x M j n hn⟩
    have hp : P z = z := DFunLike.congr_fun (cellProjection_idempotent x M j) (u : x.H.E)
    obtain ⟨w, hw⟩ := R.insert.core z z.property
    have he := upperDerivative_on_cell g R j z hp hw
    rw [upperCellAction_project_input g R.frame (compressionCount_of_data R) R.total
      (carrier_star_eq_neg R.total) j u z rfl, ← upperDerivative_cell g R j u hy] at he
    exact he ▸ hw
  have hgraph (u y : x.H.E) (hy : Graph S.operator u y) :
      Graph S.operator (P u) (P y) := by
    have h := (R.insert.closed u (Complex.I • y)).mp ((hS.2 _ _).mpr hy)
    have hclosed : IsClosed ((S.operator.graph : Set (x.H.E × x.H.E))) :=
      (S.real id measurable_id).isClosed
    have hc : Continuous (fun z : x.H.E × x.H.E => (P z.1, (-Complex.I) • P z.2)) := by fun_prop
    have h' := closure_minimal (t := (fun z : x.H.E × x.H.E =>
        (P z.1, (-Complex.I) • P z.2)) ⁻¹' (S.operator.graph : Set (x.H.E × x.H.E)))
      (s := _) ?_ (hclosed.preimage hc) h
    · apply graphMem.mpr
      change (P u, (-Complex.I) • P (Complex.I • y)) ∈ S.operator.graph at h'
      simpa only [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h'
    · rintro ⟨a,b⟩ ⟨ha,hb⟩
      change (P a, (-Complex.I) • P b) ∈ S.operator.graph
      apply graphMem.mp
      apply (hS.2 _ _).mp
      simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using
        hcore ⟨a,ha⟩ hb
  simpa only [one_mul] using stone_group_intertwines hS hS P 1 (fun u y hy => by
    simpa only [one_smul] using hgraph u y hy) s v

/-- The closed canonical upper insertion agrees with its constructed
finite-count unitary on each cell, for every group time. -/
theorem Data.insert_restrict_cell (g : GeneratorLaw p A false) (R : Data d V)
    (j : ℕ) (hK : CollisionCellBound x M j) (s : ℝ) (v : x.H.E) :
    let C := upperCellFiniteCountAction g R.frame (compressionCount_of_data R)
      R.total (carrier_star_eq_neg R.total) j hK
    cellProjection x M j (R.insert.run s v) = C.unitaryGroup s (cellProjection x M j v) := by
  let C := upperCellFiniteCountAction g R.frame (compressionCount_of_data R)
    R.total (carrier_star_eq_neg R.total) j hK
  let P := cellProjection x M j
  obtain ⟨S, hS⟩ := Boson.stone_exists R.insert.run (fun s t v => (R.insert.group s t v).symm)
    R.insert.continuous
  obtain ⟨T, hT⟩ := Boson.stone_exists C.unitaryGroup C.unitaryGroup_add C.unitaryGroup_continuous
  have hgraph v w : Graph S.operator v w → Graph T.operator (P v) (P w) := by
    intro h
    have hclosed : IsClosed (T.operator.graph : Set (x.H.E × x.H.E)) :=
      (T.real id measurable_id).isClosed
    have hom : Continuous (fun z : x.H.E × x.H.E => (P z.1, (-Complex.I) • P z.2)) := by fun_prop
    have hd := (R.insert.closed v (Complex.I • w)).mp ((hS.2 _ _).mpr h)
    have hw := closure_minimal (t := (fun z : x.H.E × x.H.E => (P z.1, (-Complex.I) • P z.2)) ⁻¹'
        (T.operator.graph : Set (x.H.E × x.H.E))) (s := _) ?_ (hclosed.preimage hom) hd
    · change ((P v, (-Complex.I) • P (Complex.I • w)) : x.H.E × x.H.E) ∈ T.operator.graph at hw
      rw [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hw
      exact graphMem.mpr hw
    · rintro ⟨v', y⟩ ⟨hv', hy⟩
      let u : collisionCoreSubmodule x := ⟨v', hv'⟩
      obtain ⟨n, _, _, hn⟩ := u.property
      let z : collisionCoreSubmodule x := ⟨P v', n, c.mass * M.edge (j+1),
        cellProjection_boundedEnergy x M j v', cellProjection_count x M j n hn⟩
      have hP : P (P v') = P v' := DFunLike.congr_fun (cellProjection_idempotent x M j) v'
      have hD := upperCellGroup_hasDerivAt g R.frame (compressionCount_of_data R)
        R.total (carrier_star_eq_neg R.total) j hK z n (cellProjection_count x M j n hn) hP
      rw [upperCellAction_project_input g R.frame (compressionCount_of_data R)
        R.total (carrier_star_eq_neg R.total) j u z rfl, ← upperDerivative_cell g R j u hy] at hD
      apply graphMem.mp
      apply (hT.2 _ _).mp
      simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using hD
  have hh := stone_group_intertwines hS hT P 1 (fun v w h => by
    simpa only [one_smul] using hgraph v w h) s v
  simpa only [one_mul] using hh

/-- The prescribed upper insertion has the collision half-phase on the
complement of the open low-energy interval in both signed free limits. -/
theorem Data.insert_translates (g : GeneratorLaw p A false) (R : Data d V)
    (hK : ∀ j, CollisionCellBound x M j) (out : Bool) :
    let q : ℝ := if out then -1/2 else 1/2
    translates x (R.insert.run 1) out
      (RadialProduct.collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)) := by
  apply R.insert_translates_of_cell_limits g out
  intro j v
  let P := cellProjection x M j
  have hc (w : x.H.E) : R.insert.run 1 (P w) = P (R.insert.run 1 w) :=
    DFunLike.congr_fun (R.cells j).eq w
  have he (t : ℝ) : P (x.F.free t v) = x.F.free t (P v) :=
    delayFreeCommutation_of_energyProjection x (cellEvent_measurable c M j) t v
  exact (upperCellGroup_free_tendsto g R j (hK j) out v).congr fun t => by
    rw [freeTranslate_apply, freeTranslate_apply, ← he, hc, R.insert_restrict_cell g j (hK j)]

/-- The normalized signed pair Schur estimate supplies the only additional
collision bound needed for the canonical upper insertion's two free limits. -/
theorem Data.insert_translates_of_signed_pairSchur (g : GeneratorLaw p A false) (R : Data d V)
    (hA : A.ratio = ratio)
    (hSchur : ∀ D, PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c false)) D)
    (out : Bool) :
    let q : ℝ := if out then -1/2 else 1/2
    translates x (R.insert.run 1) out
      (RadialProduct.collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)) :=
  R.insert_translates g (collisionCellBound_of_signedLiftCountBound g
    (signed_count_bound_of_pair_energy_schur p A hA hSchur)) out

/-- Both free graph limits on the upper clock for the prescribed pair
and original mark on the selected soft ratio. -/
theorem Data.insert_translates_prescribed (g : GeneratorLaw p A false) (R : Data d V)
    (hA : A.ratio = ratio) (out : Bool) :
    let q : ℝ := if out then -1/2 else 1/2
    translates x (R.insert.run 1) out
      (RadialProduct.collisionOn (1 - LowerClock.low x (c.mass * M.B)) (collision x q)) :=
  R.insert_translates_of_signed_pairSchur g hA (pairFibreSchurBound_energyNormalized A c false) out

end QG.Canonical.UpperClock
