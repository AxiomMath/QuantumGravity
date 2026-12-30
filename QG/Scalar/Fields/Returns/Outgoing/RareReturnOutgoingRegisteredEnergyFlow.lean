import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredNegativeWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCountDuhamel
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialClosedWeight

/-! The bounded energy defect on a physical upper cell passes from the
canonical generator core to the installed signed upper insertion. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Recognition QG.Spectral Scattering Canonical LogMass RadialDelay UpperClock

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private upperEnergySymbol_borel from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
open private finiteCount_of_commute_numberCut from QG.Scalar.Scattering.UpperClock.Operators.UpperCellClip

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private theorem upperCellEnergy_left (j : ℕ) :
    cellProjection x M j * rareReturnUpperCellEnergy x M j = rareReturnUpperCellEnergy x M j := by
  let U := cellEvent c M j
  have hU : MeasurableSet U := cellEvent_measurable c M j
  have he : ind U * U.indicator freq = U.indicator freq := by
    funext a
    change ind U a * U.indicator freq a = U.indicator freq a
    by_cases ha : a ∈ U <;> simp [ind, ha]
  ext v
  change x.F.energy.P U (x.F.energy.bounded (U.indicator freq) v) =
    x.F.energy.bounded (U.indicator freq) v
  rw [← boundedInd _ hU, boundedMul _ (indBB hU) (upperEnergySymbol_borel c M j), he]

private theorem upperCellEnergy_right (j : ℕ) :
    rareReturnUpperCellEnergy x M j * cellProjection x M j = rareReturnUpperCellEnergy x M j := by
  let U := cellEvent c M j
  have hU : MeasurableSet U := cellEvent_measurable c M j
  have he : U.indicator freq * ind U = U.indicator freq := by
    funext a
    change U.indicator freq a * ind U a = U.indicator freq a
    by_cases ha : a ∈ U <;> simp [ind, ha]
  ext v
  change x.F.energy.bounded (U.indicator freq) (x.F.energy.P U v) =
    x.F.energy.bounded (U.indicator freq) v
  rw [← boundedInd _ hU, boundedMul _ (upperEnergySymbol_borel c M j) (indBB hU), he]

/-- Bounded physical energy on a cell preserves the common collision core. -/
def rareReturnUpperCellEnergyCore (x : Realized c) (M : UpperMesh) (j : ℕ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
  ((rareReturnUpperCellEnergy x M j).toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
    (fun v => by
      obtain ⟨n, _, _, hn⟩ := v.property
      have hQ : cellProjection x M j (rareReturnUpperCellEnergy x M j v) =
          rareReturnUpperCellEnergy x M j v :=
        DFunLike.congr_fun (upperCellEnergy_left j) (v : x.H.E)
      refine ⟨n, c.mass * M.edge (j+1), ?_, ?_⟩
      · change boundedEnergy x (c.mass * M.edge (j+1)) (rareReturnUpperCellEnergy x M j v)
        rw [← hQ]
        exact cellProjection_boundedEnergy x M j _
      · refine finiteCount_of_commute_numberCut ?_ hn
        exact (bounded_commutes_of_events x.F.energy (x.F.number.P (Iic (n : ℝ)))
          (fun _ he => (energy_number_commute x he measurableSet_Iic).symm)
          (upperEnergySymbol_borel c M j)).symm)

private def upperCellProjectionCore (x : Realized c) (M : UpperMesh) (j : ℕ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
  ((cellProjection x M j).toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
    (fun v => by
      obtain ⟨n, _, _, hn⟩ := v.property
      exact ⟨n, _, cellProjection_boundedEnergy x M j v, cellProjection_count x M j n hn⟩)

variable {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : Design c M}
variable (h : FullCollisionCoreBounds p A)

attribute [local irreducible] FullCollisionCoreBounds.fullSignedRealization

variable {V : CellReserve.Data h.fullSignedRealization M ϑ}

/-- The physical energy commutator of the canonical upper generator on
cell-supported core vectors, estimated in a bounded input norm. -/
def RareReturnUpperCellCoreEnergyBound (U : UpperClock.Data d V) (j : ℕ)
    (W : Op h.fullSignedRealization.H) (K : ℝ) : Prop :=
  let X := upperCellAction h.fullSignedRealization_generator U.frame
    (fun i => (U.delay i).2.2.2.2.1) U.total j
  let E := rareReturnUpperCellEnergy h.fullSignedRealization M j
  let Ec := rareReturnUpperCellEnergyCore h.fullSignedRealization M j
  let Q := cellProjection h.fullSignedRealization M j
  ∀ u : collisionCoreSubmodule h.fullSignedRealization, Q u = u →
    ‖E (X u) - X (Ec u)‖ ≤ K * ‖W u‖

/-- A weighted estimate for the physical cell generator commutator transfers
to the same installed insertion, with the time dependence retained. -/
theorem rareReturn_upperInsertion_energy_commutator (U : UpperClock.Data d V) (j : ℕ)
    (W : Op h.fullSignedRealization.H) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hcore : RareReturnUpperCellCoreEnergyBound h U j W K)
    (hprop : ∀ (s : ℝ) (v : h.fullSignedRealization.H.E),
      let Q := cellProjection h.fullSignedRealization M j
      ‖W (U.insert.run s (Q v))‖ ≤ Real.exp (C * |s|) * ‖W (Q v)‖)
    (t : ℝ) (v : h.fullSignedRealization.H.E) :
    let E := rareReturnUpperCellEnergy h.fullSignedRealization M j
    let Q := cellProjection h.fullSignedRealization M j
    ‖E (U.insert.run t (Q v)) - U.insert.run t (E (Q v))‖ ≤
      K * Real.exp (C * |t|) * |t| * ‖W (Q v)‖ := by
  let y := h.fullSignedRealization
  let Q := cellProjection y M j
  let Qc := upperCellProjectionCore y M j
  let E := rareReturnUpperCellEnergy y M j
  let Ec := rareReturnUpperCellEnergyCore y M j
  let hc : CompressionCount d V U.frame := fun i => (U.delay i).2.2.2.2.1
  let X := upperCellAction h.fullSignedRealization_generator U.frame hc U.total j
  let G := upperFullCellGroup h U.frame hc U.total j
  have hQ (u : y.H.E) : Q (Q u) = Q u :=
    DFunLike.congr_fun (cellProjection_idempotent y M j) u
  have hEQ (u : y.H.E) : E (Q u) = E u :=
    DFunLike.congr_fun (upperCellEnergy_right j) u
  have hQE (u : y.H.E) : Q (E u) = E u :=
    DFunLike.congr_fun (upperCellEnergy_left j) u
  let Z := E.toLinearMap.comp X - X.comp Ec
  have hZ : ∀ u : collisionCoreSubmodule y, ‖Z u‖ ≤ K * ‖(W * Q) u‖ := by
    intro u
    have hXQ : X (Qc u) = X u :=
      upperCellAction_project_input _ U.frame hc U.total (carrier_star_eq_neg U.total)
        j u (Qc u) rfl
    have hEcQ : Ec (Qc u) = Ec u := Subtype.ext (hEQ u)
    have hu := hcore (Qc u) (hQ u)
    change ‖E (X (Qc u)) - X (Ec (Qc u))‖ ≤ K * ‖W (Q u)‖ at hu
    change ‖E (X u) - X (Ec u)‖ ≤ K * ‖W (Q u)‖
    rwa [hXQ, hEcQ] at hu
  obtain ⟨D₀, hD₀, hZeq⟩ := rareReturn_relative_factor (W * Q) Z hK hZ
  let D := D₀ * (W * Q)
  have hD (u : y.H.E) : ‖D u‖ ≤ K * ‖W (Q u)‖ :=
    D₀.le_of_opNorm_le hD₀ _
  have hDZ (u : collisionCoreSubmodule y) : D u = E (X u) - X (Ec u) := hZeq u
  let L : Op y.H := (-Complex.I) • D
  have hL (u : y.H.E) : Complex.I • L u = D u := by
    change Complex.I • ((-Complex.I) • D u) = D u
    simp [smul_smul, Complex.I_mul_I]
  obtain ⟨S, hS, hgraph⟩ := upperFullCellGroup_graphCore h U.frame hc U.total j
  have hreg : ∀ u w, Graph S.operator u w →
      Graph S.operator (E u) (E w - L u) := by
    intro u w hw
    let A := {q : y.H.E × y.H.E | q.1 ∈ collisionCore y ∧ Graph S.operator q.1 q.2}
    let J (q : y.H.E × y.H.E) := (E q.1, E q.2 - L q.1)
    have hJ : Continuous J := by dsimp only [J]; fun_prop
    have hsub : MapsTo J A (S.operator.graph : Set _) := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      let z : collisionCoreSubmodule y := ⟨a, ha⟩
      have hb' : Complex.I • b = X z :=
        ((hS.2 _ _).mpr hb).unique (upperFullCellGroup_derivative h U.frame hc U.total j z)
      apply graphMem.mp
      apply (hS.2 _ _).mp
      change HasDerivAt (fun s => G.U s (E a)) (Complex.I • (E b - L a)) 0
      rw [smul_sub, hL, ← map_smul E, hb', hDZ z, sub_sub_cancel]
      exact upperFullCellGroup_derivative h U.frame hc U.total j (Ec z)
    exact graphMem.mpr (closure_minimal hsub.image_subset
      (S.real id measurable_id).isClosed
      (image_closure_subset_closure_image hJ ⟨(u,w), (hgraph _ _).mp hw, rfl⟩))
  have hagree (s : ℝ) (u : y.H.E) : U.insert.run s (Q u) = G.U s (Q u) :=
    upperInsertion_run_on_cell h U j s u
  have hloc (s : ℝ) (u : y.H.E) : Q (G.U s (Q u)) = G.U s (Q u) := by
    rw [upperFullCellGroup_commutes_cell h U.frame hc U.total, hQ]
  have hbound (s : ℝ) (u : y.H.E) :
      ‖D (G.U s (Q u))‖ ≤ K * (Real.exp (C * |s|) * ‖W (Q u)‖) := by
    refine (hD _).trans ?_
    rw [hloc, ← hagree]
    exact mul_le_mul_of_nonneg_left (hprop s u) hK
  have hineq (u : y.H.E) (hu : u ∈ collisionCore y) :
      ‖E (G.U t (Q u)) - G.U t (E (Q u))‖ ≤
        K * Real.exp (C * |t|) * |t| * ‖W (Q u)‖ := by
    let z := Qc ⟨u, hu⟩
    have hz : Graph S.operator (Q u) ((-Complex.I) • X z) := by
      apply (hS.2 _ _).mp
      change HasDerivAt (fun s => G.U s (z : y.H.E)) (Complex.I • ((-Complex.I) • X z)) 0
      simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using
        upperFullCellGroup_derivative h U.frame hc U.total j z
    have hInt := trial_signed_regulator_duhamel G hS E L hreg hz t
      (L.continuous.comp (G.continuous (Q u)))
    rw [hInt]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (f := fun s => G.U (t-s) (Complex.I • L (G.U s (Q u))))
      (C := K * (Real.exp (C * |t|) * ‖W (Q u)‖)) (fun s hs => by
        rw [LinearIsometryEquiv.norm_map, hL]
        refine (hbound s u).trans ?_
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hC
        exact abs_le.mpr (uIcc_subset_Icc (by simp [abs_nonneg t]) (abs_le.mp le_rfl)
          (uIoc_subset_uIcc hs)))
    simpa only [sub_zero, mul_assoc, mul_comm |t| ‖W (Q u)‖] using hnorm
  have hclosed : IsClosed {u : y.H.E | ‖E (G.U t (Q u)) - G.U t (E (Q u))‖ ≤
      K * Real.exp (C * |t|) * |t| * ‖W (Q u)‖} := by
    apply isClosed_le <;> fun_prop
  have hfinal := closure_minimal (fun u hu => hineq u hu) hclosed (dense_collisionCore y v)
  change ‖E (U.insert.run t (Q v)) - U.insert.run t (E (Q v))‖ ≤ _
  have hmate : U.insert.run t (E (Q v)) = G.U t (E (Q v)) := by
    simpa only [hQE] using hagree t (E (Q v))
  rw [hagree, hmate]
  exact hfinal

/-- Ordinary inverse occupation gives the physical energy defect estimate
on each cell with a propagation rate specific to that cell. -/
theorem rareReturn_upperInsertion_energy_commutator_number
    (hr : OrdinaryBandReserve p A) (U : UpperClock.Data d V) (j r : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hcore : RareReturnUpperCellCoreEnergyBound h U j
      (radialNegativeWeight (radialNumber h.fullSignedRealization) 0 r) K) :
    let E := rareReturnUpperCellEnergy h.fullSignedRealization M j
    let Q := cellProjection h.fullSignedRealization M j
    let W := radialNegativeWeight (radialNumber h.fullSignedRealization) 0 r
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ), |t| ≤ 1 → ∀ v : h.fullSignedRealization.H.E,
      ‖E (U.insert.run t (Q v)) - U.insert.run t (E (Q v))‖ ≤
        K * Real.exp C * |t| * ‖W (Q v)‖ := by
  let W := radialNegativeWeight (radialNumber h.fullSignedRealization) 0 r
  obtain ⟨C, hC, hprop⟩ := upperInsertion_negative_number h hr U j r
  refine ⟨C, hC, fun t ht v => ?_⟩
  refine (rareReturn_upperInsertion_energy_commutator h U j W hK hC hcore hprop t v).trans ?_
  gcongr
  exact mul_le_of_le_one_right hC ht

/-- The eventual frozen propagation rate is uniform in the upper-cell
index. The individual core constants are retained as factors. -/
theorem rareReturn_upperInsertion_energy_commutator_frozen
    (hfr : UpperFrozenReserve p A) (U : UpperClock.Data d V) (r : ℕ) (K : ℕ → ℝ)
    (hcore : ∀ᶠ j in atTop,
      let u := M.edge (j+1)
      let W := radialNegativeWeight (upperFrozenSpectral h.fullSignedRealization u) ⌈(1+u)^66⌉₊ r
      0 ≤ K j ∧ RareReturnUpperCellCoreEnergyBound h U j W (K j)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop,
      let u := M.edge (j+1)
      let E := rareReturnUpperCellEnergy h.fullSignedRealization M j
      let Q := cellProjection h.fullSignedRealization M j
      let W := radialNegativeWeight (upperFrozenSpectral h.fullSignedRealization u) ⌈(1+u)^66⌉₊ r
      ∀ (t : ℝ), |t| ≤ 1 → ∀ v : h.fullSignedRealization.H.E,
        ‖E (U.insert.run t (Q v)) - U.insert.run t (E (Q v))‖ ≤
          K j * Real.exp C * |t| * ‖W (Q v)‖ := by
  obtain ⟨C, hC, hprop⟩ := upperInsertion_negative_frozen h hfr U r
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcore, hprop] with j hj hpropj
  dsimp only
  intro t ht v
  let W := radialNegativeWeight (upperFrozenSpectral h.fullSignedRealization (M.edge (j+1)))
    ⌈(1+M.edge (j+1))^66⌉₊ r
  refine (rareReturn_upperInsertion_energy_commutator h U j W hj.1 hC hj.2 hpropj t v).trans ?_
  have hK := hj.1
  gcongr
  exact mul_le_of_le_one_right hC ht

end QG.Scalar.Fields
