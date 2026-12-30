import QG.Scalar.BlackHoles.Binding.Occupation.ReachedStoppedCriterion
import QG.Scalar.BlackHoles.Records.Outgoing.ReturnGridPrice

/-! The physical return gate, the original successful pressure test, and
its stopped/final graph comparison after the common calibration. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Scalar.Binding
open QG.Scalar.Records (returnGate returnedColumn returnedColumn_vector)
open QG.ScalarModel.BH.Driven QG.Canonical.BH.Driven
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Microscopic.ProtectedLoanReturn

open PhysicalClockFactor (Inputs PlacementInputs Q image)
open ProtectedColumns (relative tail)
open private successfulProjection vacancyPull reached from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private adjoint_unitary from QG.Scalar.BlackHoles.Binding.Occupation.ReachedStoppedCriterion
open private graph_budget from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedColumns

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {F : Barrier}
  {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
  {C δ : ℝ} {G : Housing M d R s₀ C δ} {W : Ports E t}
  {H : HousingTensor G} {P : PortBank W}

theorem returnGate_involutive : Function.Involutive (returnGate H P) := by
  unfold returnGate QG.Scalar.Records.columnInvolutionUnitary
  exact Submodule.reflection_involutive _

theorem returnGate_adjoint : (unitaryOp (returnGate H P)).adjoint = unitaryOp (returnGate H P) := by
  rw [adjoint_unitary]
  ext u
  exact (returnGate H P).symm_apply_eq.mpr ((returnGate_involutive (H := H) (P := P) u).symm)

private def preparedEquipment (E : Base x d R) : E.kit.equipment.E :=
  E.extras.pair E.vacuum E.frame.initial

private def columnEquipment (a : JointColumn H P) : E.kit.equipment.E :=
  E.extras.pair (P.sector a.armed (loanUp d R a.level) a.number a.rest) a.rotor

/-- The field slice with the actual equipment vector in the installed split. -/
def equipmentInstall (E : Base x d R) (e : E.kit.equipment.E) (he : ‖e‖ = 1) : Iso x.H E.kit.H :=
  E.placed.toLinearIsometry.comp
    ⟨(QG.Witness.pairWith E.kit.split e).toLinearMap, fun v => by
      change ‖E.kit.split.pair v e‖ = ‖v‖
      rw [QG.Witness.pairNorm, he, mul_one]⟩

theorem equipmentInstall_apply (e : E.kit.equipment.E) (he : ‖e‖ = 1) (v : x.H.E) :
    equipmentInstall E e he v = E.placed (E.kit.split.pair v e) := rfl

/-- Return the actual record column and read the chosen installed equipment slice, in the
same ordinary field coordinates as the clock. -/
def mountedReturn (H : HousingTensor G) (P : PortBank W)
    (e : E.kit.equipment.E) (he : ‖e‖ = 1) : Between E.kit.H x.H :=
  (unitaryOp x.J.symm).comp ((equipmentInstall E e he).toContinuousLinearMap.adjoint.comp
    (unitaryOp (returnGate H P)))

variable (e : E.kit.equipment.E) (he : ‖e‖ = 1)

/-- The adjoint installs the same equipment slice and reverses the
involutive joint gate. -/
theorem mountedReturn_adjoint : (mountedReturn H P e he).adjoint =
    (unitaryOp (returnGate H P)).comp ((equipmentInstall E e he).toContinuousLinearMap.comp
      (unitaryOp x.J)) := by
  rw [mountedReturn, adjoint_comp, adjoint_comp, returnGate_adjoint, adjoint_adjoint,
    adjoint_unitary, LinearIsometryEquiv.symm_symm, comp_assoc]

theorem mountedReturn_norm_le (u : E.kit.H.E) : ‖mountedReturn H P e he u‖ ≤ ‖u‖ := by
  change ‖x.J.symm ((equipmentInstall E e he).toContinuousLinearMap.adjoint (returnGate H P u))‖ ≤ ‖u‖
  rw [x.J.symm.norm_map, ← (returnGate H P).norm_map u]
  apply ((equipmentInstall E e he).toContinuousLinearMap.adjoint.le_opNorm _).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (equipmentInstall E e he).norm_toContinuousLinearMap_le

private theorem install_adjoint_column (a : JointColumn H P) :
    (equipmentInstall E e he).toContinuousLinearMap.adjoint a.vector =
      ⟪e, columnEquipment a⟫_ℂ • a.field := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
  change ⟪equipmentInstall E e he v, a.vector⟫_ℂ = _
  rw [equipmentInstall_apply, JointColumn.vector, E.placed.inner_map_map, E.kit.split.inner, mul_comm]
  rfl

/-- On the literal joint product, compression retains the exact overlap
with the installed equipment slice after the gate. -/
theorem mountedReturn_column (a : JointColumn H P) :
    mountedReturn H P e he a.vector =
      ⟪e, columnEquipment (returnedColumn a)⟫_ℂ • x.J.symm (returnedColumn a).field := by
  change x.J.symm ((equipmentInstall E e he).toContinuousLinearMap.adjoint (returnGate H P a.vector)) = _
  rw [QG.Scalar.Records.returnGate_apply, ← returnedColumn_vector, install_adjoint_column, map_smul]

/-- The armed parked column returns to the original physical soft field
with the empty body, the arm and loan-up bits, and all other spectators. -/
theorem mountedReturn_parked (a : JointColumn H P)
    (ha : a.armed = true) (hp : a.level = some (parked d R s₀)) :
    mountedReturn H P e he a.vector =
      ⟪e, E.extras.pair (P.sector true true a.number a.rest) a.rotor⟫_ℂ • H.softIso a.soft := by
  rw [mountedReturn_column, show returnedColumn a = {a with level := none} by
    simp [returnedColumn, ha, hp]]
  simp [columnEquipment, ha, loanUp, JointColumn.field]

/-- Reading the very equipment left by the reset extracts the soft field
with unit coefficient whenever that returned equipment is normalized. -/
theorem mountedReturn_parked_matched (a : JointColumn H P)
    (ha : a.armed = true) (hp : a.level = some (parked d R s₀))
    (hm : e = E.extras.pair (P.sector true true a.number a.rest) a.rotor) :
    mountedReturn H P e he a.vector = H.softIso a.soft := by
  rw [mountedReturn_parked e he a ha hp, ← hm]
  simp [inner_self_eq_norm_sq_to_K, he]

/-- A parked column with the physical soft vacuum and matching equipment
returns to the ordinary vacuum, which is fixed by both relative maps. -/
theorem mountedReturn_parked_vacuum (a : JointColumn H P)
    (ha : a.armed = true) (hp : a.level = some (parked d R s₀)) (hv : a.soft = H.softVacuum)
    (hm : e = E.extras.pair (P.sector true true a.number a.rest) a.rotor) (hJ : x.J = f.finalMap) :
    mountedReturn H P e he a.vector = x.F.o ∧
      relative f (mountedReturn H P e he a.vector) = x.F.o ∧
      (relative f).symm (mountedReturn H P e he a.vector) = x.F.o := by
  rw [mountedReturn_parked_matched e he a ha hp hm, hv, H.vacuum, (show x.o = x.F.o from x.Q.vacuum)]
  exact ⟨rfl, ProtectedColumns.installed_vacuum_fixed f hJ⟩

/-- The unarmed stock installation is orthogonal to the returned armed
equipment, including when the ordinary field is the soft vacuum. -/
theorem stock_read_parked_zero (a : JointColumn H P)
    (ha : a.armed = true) (hp : a.level = some (parked d R s₀)) :
    E.install.toContinuousLinearMap.adjoint (returnGate H P a.vector) = 0 := by
  let e₀ := preparedEquipment E
  have he₀ : ‖e₀‖ = 1 := by
    change ‖E.extras.pair E.vacuum E.frame.initial‖ = 1
    rw [QG.Witness.pairNorm, E.norm, E.frame.prepared.1, mul_one]
  have hInstall : (equipmentInstall E e₀ he₀).toContinuousLinearMap =
      E.install.toContinuousLinearMap := by
    ext v
    exact (E.supply v).symm
  have h := mountedReturn_parked e₀ he₀ a ha hp
  have hStock : ⟪e₀, E.extras.pair (P.sector true true a.number a.rest) a.rotor⟫_ℂ = 0 := by
    change ⟪E.extras.pair E.vacuum E.frame.initial, _⟫_ℂ = 0
    rw [E.extras.inner, ← P.stock,
      P.separated false true 0 true true a.number P.blank a.rest (by simp), zero_mul]
  rw [hStock, zero_smul] at h
  change x.J.symm ((equipmentInstall E e₀ he₀).toContinuousLinearMap.adjoint (returnGate H P a.vector)) = 0 at h
  rw [hInstall, ← x.J.symm.map_zero] at h
  exact x.J.symm.injective h

section Reached

variable {w : Field x} {J : ℝ} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} [TopologicalSpace.SeparableSpace (ReachedPositiveAnalysis.Carrier a R)]
  (S : OnInputs a) (i l : Bool) (ε : ℝ)

abbrev ReachedCarrier := ReachedPressureEvents.hilbert a R

abbrev success : Op (ReachedCarrier (a := a) (R := R)) := successfulProjection i l ε

abbrev analysis : Between x.H (ReachedCarrier (a := a) (R := R)) :=
  ReachedStoppedCriterion.successfulAnalysis (R := R) S i l ε

/-- The literal adjoint of the original successful-label analysis. -/
abbrev successfulReturn : Between (ReachedCarrier (a := a) (R := R)) x.H := (analysis (R := R) S i l ε).adjoint

private theorem success_selfAdjoint : IsSelfAdjoint (success (a := a) (R := R) i l ε) :=
  (ReachedPressureEvents.labelResolution a R (Body.mark l * R^3)).symm _
    (ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε)

private theorem success_idempotent :
    success (a := a) (R := R) i l ε * success (a := a) (R := R) i l ε = success i l ε := by
  let σ := ReachedPressureEvents.labelResolution a R (Body.mark l * R^3)
  let U := ReachedPressureEvents.successfulEvent (B := B) R i ε
  have hU := ReachedPressureEvents.successfulEvent_measurable (B := B) R i ε
  change σ.P U * σ.P U = σ.P U
  rw [← σ.inter U U hU hU, inter_self]

set_option maxHeartbeats 1000000 in
/-- Reversing the tested analysis keeps its actual order. The successful
label projection comes first, followed by the physical vacancy pullback. -/
theorem successfulReturn_physical {aux : Hilbert}
    (split : Split x.H aux (ReachedCarrier (a := a) (R := R)))
    (hVac : ReachedAppliedAssembly.VacancyIntertwiner split l) :
    successfulReturn (R := R) S i l ε = (reached (R := R) S).toContinuousLinearMap.adjoint.comp
      ((vacancyPull split).adjoint.comp (success i l ε)) := by
  change (ReachedStoppedCriterion.successfulAnalysis (R := R) S i l ε).adjoint = _
  have h := congrArg ContinuousLinearMap.adjoint
    (ReachedStoppedCriterion.successfulAnalysis_eq_physical (R := R) (i := i) (ε := ε) S split hVac)
  change _ = ((success (a := a) (R := R) i l ε).comp
    ((vacancyPull split).comp (reached (R := R) S).toContinuousLinearMap)).adjoint at h
  simpa only [adjoint_comp, (success_selfAdjoint (a := a) (R := R) i l ε).adjoint_eq, comp_assoc] using h

variable (put : Iso (ReachedCarrier (a := a) (R := R)) E.kit.H)

/-- Exact comparison required of the common calibration in the mounted
return. The input already carries the original successful-label cut. -/
def CalibratedReturn : Prop :=
  ∀ z, mountedReturn H P e he (put (success i l ε z)) = successfulReturn (R := R) S i l ε z

set_option maxHeartbeats 1000000 in
/-- The common calibration can be checked by the actual source and
kit matrix elements on the same tested inputs. -/
theorem calibratedReturn_iff_pairing : CalibratedReturn (H := H) (P := P) e he S i l ε put ↔
    ∀ z v, ⟪equipmentInstall E e he (x.J v), returnGate H P (put (success i l ε z))⟫_ℂ =
      ⟪reached (R := R) S v, success i l ε z⟫_ℂ := by
  have hLeft (z) (v : x.H.E) :
      ⟪v, mountedReturn H P e he (put (success i l ε z))⟫_ℂ =
        ⟪equipmentInstall E e he (x.J v), returnGate H P (put (success i l ε z))⟫_ℂ := by
    change ⟪v, x.J.symm ((equipmentInstall E e he).toContinuousLinearMap.adjoint (returnGate H P (put (success i l ε z))))⟫_ℂ = _
    rw [← x.J.inner_map_map, x.J.apply_symm_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hRight (z) (v : x.H.E) : ⟪v, successfulReturn (R := R) S i l ε z⟫_ℂ =
      ⟪reached (R := R) S v, success i l ε z⟫_ℂ := by
    rw [show successfulReturn (R := R) S i l ε = (reached (R := R) S).toContinuousLinearMap.adjoint.comp (success i l ε)
      from ReachedStoppedCriterion.successfulAnalysis_adjoint (R := R) S, comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  exact ⟨fun h z v => (hLeft z v).symm.trans (by rw [h z, hRight]),
    fun h z => ext_inner_left ℂ fun v => (hLeft z v).trans ((h z v).trans (hRight z v).symm)⟩

set_option maxHeartbeats 1000000 in
/-- The reverse analysis applies the matched installation, the gate,
the calibrated adjoint and then the original successful projection. -/
theorem calibrated_analysis (h : CalibratedReturn (H := H) (P := P) e he S i l ε put) :
    analysis (R := R) S i l ε = (success i l ε).comp (put.toContinuousLinearMap.adjoint.comp
      ((unitaryOp (returnGate H P)).comp ((equipmentInstall E e he).toContinuousLinearMap.comp (unitaryOp x.J)))) := by
  have hMount : (mountedReturn H P e he).comp (put.toContinuousLinearMap.comp (success i l ε)) =
      successfulReturn (R := R) S i l ε := ContinuousLinearMap.ext h
  have hAdj := congrArg ContinuousLinearMap.adjoint hMount
  rwa [adjoint_comp, adjoint_comp, (success_selfAdjoint (a := a) (R := R) i l ε).adjoint_eq,
    mountedReturn_adjoint, adjoint_adjoint, comp_assoc, eq_comm] at hAdj

variable {Src : RadialEmissionBank.PhysicalSources x} {Bank : RadialEmissionBank.FactorInputs Src}
  {T : QG.Canonical.BH.IdleLaw.Table B} (A : Inputs Bank f) (L : PlacementInputs A M T)

/-- Support of the actual returned vectors. Their old parts must carry zero angle. Their
old-image complements have zero clock source by the strong dyad sum. The three displayed
image exclusions are additional hypotheses. -/
def SuccessfulSupport : Prop :=
  ∀ z : (ReachedCarrier (a := a) (R := R)).E,
    let v := successfulReturn (R := R) S i l ε z
    let old := L.oldImage.image v
    let rest := v - old
    (∀ j, tail A T j (f.occupied old) = 0) ∧
    (∀ j, (image A j).adjoint (f.occupied rest) = 0) ∧
    (∀ k j, Bank.source.level k j rest = 0) ∧
    (∀ k j, (RadialEmissionBank.physicalLevels Src true).level k j rest = 0)

/-- The cubic margin makes the old return's angle zero when the
corresponding exceptional projections of the tested return vanish. -/
theorem successfulSupport_of_margin (bad : ℕ → Set PhysicalClockFactor.Label)
    (hBad : ∀ j, MeasurableSet (bad j)) {κ : ℝ} (hR : 1 ≤ R) (hκ : 2 ≤ κ * R^2)
    (hAge : ∀ j y, y ∉ bad j → r y.1.1 ≤ 4 * R ∧ y.2 + κ * R^3 < IdleLaw.opens y.1)
    (hOld : ∀ z j, (A.resolution j).P (bad j)
      (Q A j (f.occupied (L.oldImage.image (successfulReturn (R := R) S i l ε z)))) = 0)
    (hRest : ∀ z,
      let v := successfulReturn (R := R) S i l ε z
      let rest := v - L.oldImage.image v
      (∀ j, (image A j).adjoint (f.occupied rest) = 0) ∧
      (∀ k j, Bank.source.level k j rest = 0) ∧
      (∀ k j, (RadialEmissionBank.physicalLevels Src true).level k j rest = 0)) :
    SuccessfulSupport (R := R) S i l ε A L := by
  intro z
  refine ⟨fun j => ?_, hRest z⟩
  exact ReachedStoppedCriterion.activation_tail_zero_of_supported_age (T := T) A j _
    (hBad j) hR hκ (hAge j) (hOld z j)

/-- Both relative maps fix the exact original successful return range. -/
theorem successfulReturn_fixed (h : SuccessfulSupport (R := R) S i l ε A L) (z : (ReachedCarrier (a := a) (R := R)).E) :
    relative f (successfulReturn (R := R) S i l ε z) = successfulReturn (R := R) S i l ε z ∧
      (relative f).symm (successfulReturn (R := R) S i l ε z) = successfulReturn (R := R) S i l ε z := by
  have hs := ReachedStoppedCriterion.stoppedOnSuccess_of_projected_return_support
    (R := R) (i := i) (l := l) (ε := ε) S A L h
  have he := (ReachedStoppedCriterion.stoppedOnSuccess_iff_adjoint_range (R := R) S).mp hs z
  exact ⟨he, (relative f).symm_apply_eq.mpr he.symm⟩

/-- The kept mounted loan-return column and its reverse are exactly
fixed whenever the reached support and common calibration match. -/
theorem mounted_success_fixed (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hSupport : SuccessfulSupport (R := R) S i l ε A L) (z : (ReachedCarrier (a := a) (R := R)).E) :
    relative f (mountedReturn H P e he (put (success i l ε z))) = mountedReturn H P e he (put (success i l ε z)) ∧
      (relative f).symm (mountedReturn H P e he (put (success i l ε z))) = mountedReturn H P e he (put (success i l ε z)) := by
  rw [hCal z]
  exact successfulReturn_fixed (R := R) S i l ε A L hSupport z

/-- The original successful reverse analysis hinges only on the tested
range. The equality holds on arbitrary field inputs in both directions. -/
theorem successfulAnalysis_fixed (h : SuccessfulSupport (R := R) S i l ε A L) :
    (analysis (R := R) S i l ε).comp (unitaryOp (relative f)) = analysis (R := R) S i l ε ∧
      (analysis (R := R) S i l ε).comp (unitaryOp (relative f).symm) = analysis (R := R) S i l ε := by
  have hs := ReachedStoppedCriterion.stoppedOnSuccess_of_projected_return_support
    (R := R) (i := i) (l := l) (ε := ε) S A L h
  have he := (ReachedStoppedCriterion.stoppedOnSuccess_iff_analysis (R := R) S).mp hs
  refine ⟨he.symm, ?_⟩
  ext v
  have hv := DFunLike.congr_fun he ((relative f).symm v)
  change analysis (R := R) S i l ε ((relative f).symm v) = analysis (R := R) S i l ε (relative f ((relative f).symm v)) at hv
  rwa [(relative f).apply_symm_apply] at hv

/-- This is the squared Hilbert rejection at the original successful
label test, before contraction by the mounted read. -/
theorem rejected_norm_sq (z : (ReachedCarrier (a := a) (R := R)).E) :
    ‖z - success i l ε z‖ ^ 2 = ‖z‖ ^ 2 - ‖success i l ε z‖ ^ 2 := by
  let g := success (a := a) (R := R) i l ε
  have hOrth : ⟪g z, z - g z⟫_ℂ = 0 := by
    rw [← g.adjoint_inner_right, (success_selfAdjoint (a := a) (R := R) i l ε).adjoint_eq, map_sub]
    change ⟪z, g z - (g * g) z⟫_ℂ = _
    rw [success_idempotent (a := a) (R := R) i l ε, sub_self, inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth
  have he : g z + (z - g z) = z := by abel
  rw [he] at h
  simp only [pow_two]
  linarith only [h]

/-- The rejected norm is read from the norm of the original successful
analysis when the ambient input is the actual full reached column. -/
theorem reached_rejected_norm_sq (v : x.H.E) :
    ‖reached (R := R) S v - success i l ε (reached (R := R) S v)‖ ^ 2 = ‖v‖ ^ 2 - ‖analysis (R := R) S i l ε v‖ ^ 2 := by
  rw [rejected_norm_sq (a := a) (R := R) i l ε, (reached (R := R) S).norm_map]
  rfl

/-- The damaged physical column is the actual mounted return minus the
calibrated successful part of the corresponding undamaged kit input. -/
def damagedTail (u : E.kit.H.E) (z : (ReachedCarrier (a := a) (R := R)).E) : x.H.E :=
  mountedReturn H P e he (u - put (success i l ε z))

/-- A kit defect and the rejected reached tail contribute separately
before the actual mounted return contraction. -/
theorem damagedTail_norm_le (u : E.kit.H.E) (z : (ReachedCarrier (a := a) (R := R)).E) :
    ‖damagedTail (H := H) (P := P) e he i l ε put u z‖ ≤ ‖u - put z‖ + ‖z - success i l ε z‖ := by
  apply (mountedReturn_norm_le e he _).trans
  have h : u - put (success i l ε z) = (u - put z) + put (z - success i l ε z) := by rw [map_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [put.norm_map])

/-- In both relative directions the full difference comes exactly from
the same physical damaged or rejected tail after the gate. -/
theorem return_differences (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hSupport : SuccessfulSupport (R := R) S i l ε A L)
    (u : E.kit.H.E) (z : (ReachedCarrier (a := a) (R := R)).E) :
    let v := mountedReturn H P e he u
    let e := damagedTail (H := H) (P := P) e he i l ε put u z
    relative f v - v = relative f e - e ∧ (relative f).symm v - v = (relative f).symm e - e := by
  obtain ⟨hF, hS⟩ := mounted_success_fixed e he S i l ε put A L hCal hSupport z
  dsimp only [damagedTail]
  constructor
  · rw [map_sub, map_sub, hF]; abel
  · rw [map_sub, map_sub, hS]; abel

open QG.Spectral (transportBound)

set_option maxHeartbeats 1200000 in
/-- Both graph directions follow from the Hilbert damage and rejection
bounds and the actual higher graph bounds on the residual tail. -/
theorem return_graphs (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hSupport : SuccessfulSupport (R := R) S i l ε A L)
    (u : E.kit.H.E) (z : (ReachedCarrier (a := a) (R := R)).E)
    {stop final : Spectrum x.H} (hs : stop.nonnegative) (hf : final.nonnegative)
    (hTrans : Transported stop final (relative f)) {q D E₀ K : ℝ} (hq : 0 ≤ q)
    (hDamage : ‖u - put z‖ ≤ D) (hRejected : ‖z - success i l ε z‖ ≤ E₀)
    (hStop : stop.graphBound (2*q) (damagedTail (H := H) (P := P) e he i l ε put u z) K)
    (hFinal : final.graphBound (2*q) (damagedTail (H := H) (P := P) e he i l ε put u z) K) :
    let v := mountedReturn H P e he u
    let bound := Real.sqrt ((2*(D + E₀)) * (K + K))
    final.graphBound q (relative f v - v) bound ∧
      stop.graphBound q ((relative f).symm v - v) bound := by
  let err := damagedTail (H := H) (P := P) e he i l ε put u z
  have hn : ‖err‖ ≤ D + E₀ :=
    (damagedTail_norm_le e he i l ε put u z).trans (add_le_add hDamage hRejected)
  have hNorm : ‖relative f err - err‖ ≤ 2*(D + E₀) :=
    (norm_sub_le _ _).trans (by rw [(relative f).norm_map, two_mul]; exact add_le_add hn hn)
  have hh := ProtectedColumns.two_face_graph_difference_bound hs hf hTrans hq err hNorm hStop hFinal
  obtain ⟨hF, hS⟩ := return_differences e he S i l ε put A L hCal hSupport u z
  exact ⟨hF.symm ▸ hh.1, hS.symm ▸ hh.2⟩

set_option maxHeartbeats 1200000 in
/-- Move both graph bounds through the actual final and stopped field
identifications. In particular the forward graph uses `x.D.energy`. -/
theorem return_true_graphs (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hSupport : SuccessfulSupport (R := R) S i l ε A L)
    (u : E.kit.H.E) (z : (ReachedCarrier (a := a) (R := R)).E)
    {stop final stoppedEnergy : Spectrum x.H} (hs : stop.nonnegative) (hf : final.nonnegative)
    (hTrans : Transported stop final (relative f)) (hS : Transported stop stoppedEnergy f.stopped)
    (hF : Transported final x.D.energy x.J) {q D E₀ K : ℝ} (hq : 0 ≤ q)
    (hDamage : ‖u - put z‖ ≤ D) (hRejected : ‖z - success i l ε z‖ ≤ E₀)
    (hStop : stop.graphBound (2*q) (damagedTail (H := H) (P := P) e he i l ε put u z) K)
    (hFinal : final.graphBound (2*q) (damagedTail (H := H) (P := P) e he i l ε put u z) K) :
    let v := mountedReturn H P e he u
    let bound := Real.sqrt ((2*(D + E₀)) * (K + K))
    x.D.energy.graphBound q (x.J (relative f v - v)) bound ∧
      stoppedEnergy.graphBound q (f.stopped ((relative f).symm v - v)) bound := by
  have hh := return_graphs e he S i l ε put A L hCal hSupport u z hs hf hTrans hq hDamage hRejected hStop hFinal
  exact ⟨(transportBound hF _ _ _).mp hh.1, (transportBound hS _ _ _).mp hh.2⟩

set_option maxHeartbeats 1200000 in
/-- At any scale where the two norm losses and the higher graphs hold,
the same power budget controls both true-energy graph differences. -/
theorem return_true_graphs_power (hCal : CalibratedReturn (H := H) (P := P) e he S i l ε put)
    (hSupport : SuccessfulSupport (R := R) S i l ε A L)
    (u : E.kit.H.E) (z : (ReachedCarrier (a := a) (R := R)).E)
    {stop final stoppedEnergy : Spectrum x.H} (hs : stop.nonnegative) (hf : final.nonnegative)
    (hTrans : Transported stop final (relative f)) (hS : Transported stop stoppedEnergy f.stopped)
    (hF : Transported final x.D.energy x.J) {q : ℝ} (hq : 0 ≤ q) (hR : 2 ≤ R) (m n : ℕ)
    (hDamage : ‖u - put z‖ ≤ (R^(2*m+n+3))⁻¹)
    (hRejected : ‖z - success i l ε z‖ ≤ (R^(2*m+n+3))⁻¹)
    (hStop : stop.graphBound (2*q) (damagedTail (H := H) (P := P) e he i l ε put u z) (R^n))
    (hFinal : final.graphBound (2*q) (damagedTail (H := H) (P := P) e he i l ε put u z) (R^n)) :
    let v := mountedReturn H P e he u
    x.D.energy.graphBound q (x.J (relative f v - v)) (R^m)⁻¹ ∧
      stoppedEnergy.graphBound q (f.stopped ((relative f).symm v - v)) (R^m)⁻¹ := by
  obtain ⟨⟨a, ha, han⟩, ⟨b, hb, hbn⟩⟩ :=
    return_true_graphs e he S i l ε put A L hCal hSupport u z hs hf hTrans hS hF hq
      hDamage hRejected hStop hFinal
  have h := graph_budget hR m n
  have hFactor : 2 * ((R^(2*m+n+3))⁻¹ + (R^(2*m+n+3))⁻¹) =
      4 * (R^(2*m+n+3))⁻¹ := by ring
  rw [hFactor] at han hbn
  exact ⟨⟨a, ha, han.trans h⟩, ⟨b, hb, hbn.trans h⟩⟩

end Reached

end QG.Scalar.Microscopic.ProtectedLoanReturn
