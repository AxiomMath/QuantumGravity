import QG.Scalar.Scattering.UpperClock.Operators.UpperCellSandwich
import QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow

/-! The exact upper cell group with its bounded ordinary perturbation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay RadialGroup LogMass QG.Scalar.Scattering

open private upperCellInput upperCellInput_cell upperCellInput_energy upperCellInputCore
  upperCellRadialInputCore upperCellSandwich upperCellSandwich_apply upperCellSandwich_selfAdjoint
  upperCellBaseCut upperCellBaseCut_eq upperCellBaseValue upperCellBaseValue_count
  upperCellBaseCountAction from QG.Scalar.Scattering.UpperClock.Operators.UpperCellSandwich
open private countP mem_countCore from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private collisionColumn collisionColumn_graph cellRadial_cell_left generator_cell_graph
  adjoint_commute_of_projection
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClock_installedBounds lowerClock_coreK_full_eq
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable {p : Packets x} {A : CollisionData}

private def upperCellBaseGroup (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op) (j : ℕ) :
    BoundedInteraction.Group x.H where
  U := (upperCellBaseCountAction L F hc T hT j).unitaryGroup
  add := (upperCellBaseCountAction L F hc T hT j).unitaryGroup_add
  continuous := (upperCellBaseCountAction L F hc T hT j).unitaryGroup_continuous

private theorem upperCellBaseGroup_derivative (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op) (j : ℕ)
    (u : collisionCoreSubmodule x) :
    HasDerivAt (fun t => (upperCellBaseGroup L F hc T hT j).U t u)
      (Complex.I • upperCellBaseValue L F hc T j u) 0 := by
  obtain ⟨n, _, _, hn⟩ := u.property
  let G := upperCellBaseCountAction L F hc T hT j
  have hd := G.unitaryGroup_hasDerivAt_zero (v := (u : x.H.E)) ((mem_countCore x n u).mpr hn)
  change HasDerivAt (fun t => G.unitaryGroup t u)
    (Complex.I • upperCellBaseCut (d := d) (V := V) L F T j (n+1) u) 0 at hd
  rw [upperCellBaseCut_eq L F hc T j le_rfl u hn] at hd
  exact hd

private def upperCellBoundedOrdinary (h : FullCollisionCoreBounds p A) (F : CellFrame.Data x M X)
    (T : Carrier x ϑ width) (j : ℕ) : Op x.H :=
  upperCellSandwich (upperCellInput (d := d) (V := V) F j) (cellRadial (M := M) T j)
    (h.ordinaryBandOperator (c.mass * M.edge (j+1)))

/-- The upper unitary on one energy cell for the full signed collision data.
The one-step generator carries the adjusted quartic and both marked lifts,
and the higher ordinary terms enter as a bounded perturbation. -/
def upperFullCellGroup (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ) :
    BoundedInteraction.Group h.fullSignedRealization.H :=
  (upperCellBaseGroup (lowerClock_installedBounds h).baseOneStepLift
    F hc T (carrier_star_eq_neg T) j).perturb (upperCellBoundedOrdinary (d := d) (V := V)
    (lowerClock_installedBounds h) F T j) (upperCellSandwich_selfAdjoint
    (cellRadial_skew T j (carrier_star_eq_neg T)) ((lowerClock_installedBounds h).ordinaryBandOperator_selfAdjoint _))

private theorem upperFullCellAction_eq (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ)
    (u : collisionCoreSubmodule h.fullSignedRealization) :
    upperCellAction h.fullSignedRealization_generator F hc T j u =
      Complex.I • (upperCellBaseValue (lowerClock_installedBounds h).baseOneStepLift F hc T j u +
        upperCellBoundedOrdinary (d := d) (V := V) (lowerClock_installedBounds h) F T j u) := by
  let y := h.fullSignedRealization
  let H := lowerClock_installedBounds h
  let g := h.fullSignedRealization_generator
  let D := compress d V F j
  let P := cellProjection y M j
  let J := upperCellInput (d := d) (V := V) F j
  let B := cellRadial (M := M) T j
  let E := c.mass * M.edge (j+1)
  let b := upperCellInputCore F hc j u
  let r := upperCellRadialInputCore F hc T j u
  let hD (v : y.H.E) (hv : v ∈ collisionCore y) := compress_collisionCore F hc j hv
  let hBD (v : y.H.E) (hv : v ∈ collisionCore y) := cellRadial_collisionCore (M := M) T j (hD v hv)
  have hPd : P (D u) = J u := DFunLike.congr_fun (compress_cell_commute (d := d) (V := V) F j).symm.eq (u : y.H.E)
  have hBK : B (D u) = B (J u) := by
    rw [← hPd]
    have hBP : B * P = B := by
      change P * T.op * P * P = P * T.op * P
      rw [mul_assoc, cellProjection_idempotent]
    exact (DFunLike.congr_fun hBP (D u)).symm
  have hgraph (w : collisionCoreSubmodule y) : Graph y.K.operator w (H.fullCoreOperator w) := by
    change Graph h.fullSignedSpectrum.operator _ _
    rw [h.fullSignedSpectrum_operator]
    exact graphMem.mpr (LinearPMap.le_graph_of_le H.fullCoreOperator.le_closure (H.fullCoreOperator.mem_graph w))
  have hK₁ : B (collisionColumn g D hD u) = B (H.fullCoreOperator b) := by
    have h₀ := collisionColumn_graph g D hD u
    have hp := generator_cell_graph (M := M) g j h₀
    change Graph y.K.operator (P (D u)) (P (collisionColumn g D hD u)) at hp
    rw [hPd] at hp
    have he := QG.Spectral.graphUnique hp (hgraph b)
    rw [← he]
    have hBP : B * P = B := by
      change P * T.op * P * P = P * T.op * P
      rw [mul_assoc, cellProjection_idempotent]
    exact (DFunLike.congr_fun hBP (collisionColumn g D hD u)).symm
  have hK₂ : collisionColumn g (B * D) hBD u = H.fullCoreOperator r := by
    have hh := collisionColumn_graph g (B * D) hBD u
    change Graph y.K.operator (B (D u)) _ at hh
    rw [hBK] at hh
    exact QG.Spectral.graphUnique hh (hgraph r)
  have hKr : P (H.fullCoreOperator r) = H.fullCoreOperator r := by
    have hh := generator_cell_graph (M := M) g j (hgraph r)
    have hr : P r = r := cellRadial_cell_left T j _
    change Graph y.K.operator (P r) (P (H.fullCoreOperator r)) at hh
    rw [hr] at hh
    exact QG.Spectral.graphUnique hh (hgraph r)
  have hDb (w : y.H.E) (hw : P w = w) : J.adjoint w = D.adjoint w := by
    have hj : J.adjoint = P * D.adjoint := by
      change star (D * P) = P * star D
      rw [star_mul, (cellProjection_selfAdjoint y M j).star_eq]
    rw [hj]
    have hcomm := adjoint_commute_of_projection (compress_cell_commute (d := d) (V := V) F j)
      (cellProjection_selfAdjoint y M j)
    change P (D.adjoint w) = _
    exact (DFunLike.congr_fun hcomm.symm.eq w).trans (congrArg D.adjoint hw)
  have hcut (w : collisionCoreSubmodule y) (hw : boundedEnergy y E w) :
      H.ordinaryBandOperator E w = H.ordinaryCoreOperator w := by
    rw [H.ordinaryBandOperator_core]
    congr 1
    exact Subtype.ext ((energyCutCore_coe E w).trans hw)
  have hb := hcut b (upperCellInput_energy F j u)
  have hr := hcut r (cellRadial_boundedEnergy T j _)
  have hcI : Complex.I * (Complex.I / 4) = -(1/4 : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
  change (-(1/4 : ℂ)) • D.adjoint
    (B (collisionColumn g D hD u) + collisionColumn g (B * D) hBD u) = _
  rw [hK₁, hK₂, ← hDb _ (by rw [map_add, hKr, cellRadial_cell_left T j]),
    H.fullCoreOperator_eq_add, H.fullCoreOperator_eq_add, ← hb, ← hr]
  rw [upperCellBaseValue, upperCellBoundedOrdinary, upperCellSandwich_apply, ← smul_add, smul_smul, hcI]
  congr 1
  change J.adjoint (B (H.baseCoreOperator b + H.ordinaryBandOperator E b) +
      (H.baseCoreOperator r + H.ordinaryBandOperator E r)) =
    J.adjoint (B (H.baseCoreOperator b) + H.baseCoreOperator r) +
      J.adjoint (B (H.ordinaryBandOperator E b) + H.ordinaryBandOperator E r)
  simp only [map_add]
  abel

/-- The full physical cell generator is the strong derivative on the common
collision core. The column also vanishes on the cell complement. -/
theorem upperFullCellGroup_derivative (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ)
    (u : collisionCoreSubmodule h.fullSignedRealization) :
    HasDerivAt (fun t => (upperFullCellGroup h F hc T j).U t u)
      (upperCellAction h.fullSignedRealization_generator F hc T j u) 0 := by
  rw [upperFullCellAction_eq h F hc T j u]
  apply ((upperCellBaseGroup (lowerClock_installedBounds h).baseOneStepLift F hc T
    (carrier_star_eq_neg T) j).orbit_hasDerivAt_zero_iff _ _ _).mpr
  rw [add_sub_cancel_right]
  exact upperCellBaseGroup_derivative _ F hc T (carrier_star_eq_neg T) j u

local instance : NormedAlgebra ℚ (Op x.H) := NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

private theorem upperCellSandwich_mul_eq_zero {D B K R : Op x.H} (hR : D * R = 0) :
    upperCellSandwich D B K * R = 0 := by
  rw [upperCellSandwich, smul_mul_assoc, mul_assoc, hR, mul_zero, smul_zero]

private theorem upperCellBaseGroup_fixes_operator (L : OneStepCollisionLift x)
    (F : CellFrame.Data x M X) (hc : CompressionCount d V F) (T : Carrier x ϑ width)
    (hT : star T.op = -T.op) (j : ℕ) {R : Op x.H}
    (hR : upperCellInput (d := d) (V := V) F j * R = 0) (s : ℝ) (v : x.H.E) :
    (upperCellBaseGroup L F hc T hT j).U s (R v) = R v := by
  let G := upperCellBaseCountAction L F hc T hT j
  change G.unitaryGroup s (R v) = R v
  apply tendsto_nhds_unique (G.unitaryGroup_tendsto s (R v))
  apply tendsto_const_nhds.congr
  intro N
  have hzero : G.compression N * R = 0 := upperCellSandwich_mul_eq_zero hR
  have h : SemiconjBy R (0 : Op x.H) (s • (Complex.I • G.compression N)) := by
    rw [SemiconjBy, mul_zero, smul_mul_assoc, smul_mul_assoc, hzero, smul_zero, smul_zero]
  have he := h.exp_right
  rw [SemiconjBy, NormedSpace.exp_zero, mul_one] at he
  exact DFunLike.congr_fun he v

private theorem upperFullCellGroup_fixes_operator (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ) {R : Op h.fullSignedRealization.H}
    (hR : upperCellInput (d := d) (V := V) F j * R = 0) (s : ℝ) (v : h.fullSignedRealization.H.E) :
    (upperFullCellGroup h F hc T j).U s (R v) = R v := by
  let H := lowerClock_installedBounds h
  let G := upperCellBaseGroup H.baseOneStepLift F hc T (carrier_star_eq_neg T) j
  let B := upperCellBoundedOrdinary (d := d) (V := V) H F T j
  let K := G.coefficient B
  have hG (t : ℝ) : G.U t (R v) = R v := upperCellBaseGroup_fixes_operator _ F hc T _ j hR t v
  have hB : B (R v) = 0 := DFunLike.congr_fun (upperCellSandwich_mul_eq_zero (B :=
    cellRadial (M := M) T j) (K := H.ordinaryBandOperator (c.mass * M.edge (j+1))) hR) v
  have hc (t : ℝ) : K.op t (R v) = 0 := by
    rw [show K = G.coefficient B from rfl, BoundedInteraction.Group.coefficient_apply,
      hG, hB, smul_zero, map_zero]
  have hs : K.solve (R v) = fun _ => R v := by
    refine K.solution_unique (t₀ := 0) (K.hasDerivAt_solve (R v)) (fun t => ?_) (K.solve_zero_time (R v))
    rw [hc]
    exact hasDerivAt_const t (R v)
  change G.U s (K.solve (R v) s) = R v
  rw [hs, hG]

theorem upperFullCellGroup_fixes_complement (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ) (s : ℝ) (v : h.fullSignedRealization.H.E) :
    (upperFullCellGroup h F hc T j).U s ((1 - cellProjection h.fullSignedRealization M j) v) =
      (1 - cellProjection h.fullSignedRealization M j) v := by
  apply upperFullCellGroup_fixes_operator h F hc T j _ s v
  rw [upperCellInput, mul_assoc, mul_sub, mul_one, cellProjection_idempotent, sub_self, mul_zero]

theorem upperFullCellGroup_fixes_protected (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ)
    (hid : protectedSpace V F j * protectedSpace V F j = protectedSpace V F j)
    (s : ℝ) (v : h.fullSignedRealization.H.E) :
    (upperFullCellGroup h F hc T j).U s (protectedSpace V F j v) = protectedSpace V F j v := by
  apply upperFullCellGroup_fixes_operator h F hc T j _ s v
  have hz : (1 - protectedSpace V F j) * protectedSpace V F j = 0 := by
    rw [sub_mul, one_mul, hid, sub_self]
  rw [upperCellInput, mul_assoc, protectedSpace_cell_left, compress, mul_assoc, hz, mul_zero]

theorem upperFullCellGroup_commutes_cell (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ) (s : ℝ) (v : h.fullSignedRealization.H.E) :
    cellProjection h.fullSignedRealization M j ((upperFullCellGroup h F hc T j).U s v) =
      (upperFullCellGroup h F hc T j).U s (cellProjection h.fullSignedRealization M j v) := by
  let P := cellProjection h.fullSignedRealization M j
  let R : Op h.fullSignedRealization.H := 1 - P
  let G := upperFullCellGroup h F hc T j
  have hfix (t : ℝ) : unitaryOp (G.U t) * R = R :=
    ContinuousLinearMap.ext fun z => upperFullCellGroup_fixes_complement h F hc T j t z
  have hs : (G.U (-s)).symm = G.U s := by
    ext z
    apply (G.U (-s)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, G.neg_apply]
  have hr := congrArg star (hfix (-s))
  rw [star_mul, show star R = R by rw [show R = 1-P from rfl, star_sub, star_one,
    (cellProjection_selfAdjoint h.fullSignedRealization M j).star_eq],
    show star (unitaryOp (G.U (-s))) = unitaryOp (G.U (-s)).symm from (G.U (-s)).adjoint_eq_symm,
    hs] at hr
  have he : Commute R (unitaryOp (G.U s)) := hr.trans (hfix s).symm
  have hp : Commute P (unitaryOp (G.U s)) := by
    simpa only [R, sub_sub_cancel] using (Commute.one_left (unitaryOp (G.U s))).sub_left he
  exact DFunLike.congr_fun hp.eq v

end QG.Canonical.UpperClock
