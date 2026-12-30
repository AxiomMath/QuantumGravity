import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredInactive
import QG.Scalar.Integration.Experiments.RegisteredMarkedPlaced
import QG.Scalar.Integration.Placement.RegisteredFixedCopy

/-! The inactive inverse for the physical marked opening. -/

noncomputable section

open Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral QG.Boson QG.Witness

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration
open QG.Scalar.Binding.MovingShiftGraph (HeadBand)
open QG.Scalar.Binding.BindingCompletion (operator_fixed unitaryOp_eq)
open RadialEmissionBank (physicalLevels physicalLevel_reads)
open private adjoint_of_protected_head head_adjoint_zero
  from QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredInactive
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock
open private late_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation
open private emission_head_fixed from QG.Scalar.Integration.Placement.RegisteredPlacedHeads

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : RegisteredReserveInputs (.marked T)}
    (L : QG.Scalar.Integration.Marked.Opening O) (P : PrincipalFactors c)

local notation "x₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "E" => (show Spectrum completedHilbert from (x₀).F.energy)
set_option quotPrecheck false in
local notation "V" => (show Unitary completedHilbert completedHilbert from P.placement.map)
set_option quotPrecheck false in
local notation "bind" => (show Unitary completedHilbert completedHilbert from (QG.Scalar.Binding.PrivateBinding.bind T).map)
set_option quotPrecheck false in
local notation "B₀" => (show QG.Scalar.Binding.BindingCompletion.Data completedHilbert from
  QG.Scalar.Binding.BindingChainAssembly.completionData T.chains)
set_option quotPrecheck false in
local notation "M" => QG.Scalar.Binding.OccupiedColumn.Reserve.shifts (.marked T) O.analyse O.budget
  O.heads O.actions O.covariance O.lateApart
set_option quotPrecheck false in
local notation "X" => (show QG.Scalar.Binding.BindingCompletion.Data completedHilbert from
  QG.Scalar.Binding.MovingCompletion.completion (M).completion)
set_option quotPrecheck false in
local notation "Y" => (show QG.Scalar.Binding.BindingCompletion.Data completedHilbert from
  RadialEmissionBank.completion L.bank)
set_option quotPrecheck false in
local notation "R" => (show ClockBlocks completedHilbert ℕ from PhysicalClockFactor.blocks (L.clock P))
set_option quotPrecheck false in
local notation "U" => (bind).trans (V)

private theorem marked_occupied_head_zero (v : completedHilbert.E) (h : ∀ j, O.Q j v = 0) :
    (X).head.adjoint v = 0 := by
  apply head_adjoint_zero
  exact ((M).completion.lateSum v).unique (hasSum_zero.congr_fun fun j => by
    change (M).late.level 0 j v = 0
    exact (DFunLike.congr_fun (late_eq M j) v).trans (h j))

private theorem marked_late_zero_on_fixed (v : completedHilbert.E) (j : ℕ) :
    O.Q j (T.fixed.fixed v) = 0 := by
  let F : Op completedHilbert := T.fixed.fixed
  let Q : Op completedHilbert := O.Q j
  have hQ : star Q = Q := (O.project j).isSelfAdjoint.star_eq
  have hF : star F = F := (B₀).project.isSelfAdjoint.star_eq
  have hzero : F * Q = 0 := ContinuousLinearMap.ext (O.fixed j)
  have hz := congrArg star hzero
  rw [star_mul, hQ, hF, star_zero] at hz
  exact DFunLike.congr_fun hz v

private theorem marked_radial_placed (j : ℕ) (v : completedHilbert.E)
    (radial : ∀ j v, (EmissionBanks.depthPatch x₀ (true, j) 0).reads v → V v = v) :
    (U) ((physicalLevels L.sources true).level 0 j v) = (physicalLevels L.sources true).level 0 j v := by
  have hb := RegisteredEmission.Reserve.binding_radial T L.sources true 0 j v
  exact (congrArg (fun z => V z) hb).trans
    (radial j _ (physicalLevel_reads L.sources true 0 j v))

private theorem marked_inactive_split
    (strips : RegisteredHead.OnStrips x₀ n V)
    (radial : ∀ j v, (EmissionBanks.depthPatch x₀ (true, j) 0).reads v → V v = v)
    (u : completedHilbert.E) (hu : ∀ j, ((R).block j).activeProjection u = 0) :
    let pre := (U) u
    let fixed : completedHilbert.E := T.fixed.fixed ((bind).symm pre)
    let emitted : completedHilbert.E := L.bank.head.adjoint pre
    let ordinary : completedHilbert.E := responseInverseShift Y
      (responseInverseShift X (responseInverseShift B₀ ((V).symm pre)))
    (RadialEmissionBank.factorUnitary L.bank).symm (O.occupied.map.symm
      (PhysicalClockFactor.unitary (L.clock P) u)) = fixed + emitted + ordinary := by
  intro pre fixed emitted ordinary
  let b := (B₀).head.adjoint pre
  let q := responseInverseShift B₀ ((V).symm pre)
  have hb : T.fixed.fixed b = b := response_completion_inverse_head_fixed B₀ pre
  have hFixed : b = fixed := by
    have h : unitaryOp (bind) * (show Op completedHilbert from T.fixed.fixed) = (B₀).head := by
      change unitaryOp (QG.Scalar.Binding.BindingCompletion.unitary B₀) * (B₀).fixed = (B₀).head
      rw [unitaryOp_eq, operator_fixed]
    have hs : star (unitaryOp (bind)) = unitaryOp ((bind).symm) := (bind).adjoint_eq_symm
    have hf := congrArg star h
    have hP : star (show Op completedHilbert from T.fixed.fixed) = T.fixed.fixed :=
      (B₀).project.isSelfAdjoint.star_eq
    rw [star_mul, hP, hs] at hf
    exact (DFunLike.congr_fun hf pre).symm
  have hBind : u = b + q := by
    have hB : (B₀).head.adjoint ((V).symm pre) = b :=
      adjoint_of_protected_head _ _ (RegisteredHead.head_fixed T.chains strips) pre
    have he := response_completion_inverse_split B₀ ((V).symm pre)
    rw [hB] at he
    have hp : (V).symm pre = (bind) u := (V).symm_apply_apply ((bind) u)
    have hCancel : (QG.Scalar.Binding.BindingCompletion.unitary B₀).symm ((V).symm pre) = u :=
      (congrArg (bind).symm hp).trans ((bind).symm_apply_apply u)
    exact hCancel.symm.trans he
  have hQ (j : ℕ) : O.Q j u = 0 :=
    (((R).block j).active_zero_iff u).mp (hu j) |>.1
  have hX : (X).head.adjoint u = 0 := marked_occupied_head_zero (O := O) u hQ
  have hXb : (X).head.adjoint b = 0 := by
    apply marked_occupied_head_zero (O := O)
    intro j
    rw [← hb]
    exact marked_late_zero_on_fixed (O := O) b j
  let shift := responseInverseShift X
  have hOrd : O.occupied.map.symm u = b + shift q := by
    have h₀ : O.occupied.map.symm u = shift u :=
      (response_completion_inverse_split X u).trans (by rw [hX, zero_add])
    have h₁ : shift b = b := by
      have he := response_completion_inverse_split X b
      rw [hXb, zero_add] at he
      have hb' : O.occupied.map.symm b = b :=
        (congrArg O.occupied.map.symm hb).symm.trans ((O.occupied_fixed b).2.trans hb)
      exact he.symm.trans hb'
    calc
      _ = shift u := h₀
      _ = shift (b + q) := congrArg shift hBind
      _ = b + shift q := (map_add shift b q).trans (congrArg (· + shift q) h₁)
  let Z := O.occupied.map.trans (U)
  have hFix (j : ℕ) (v : completedHilbert.E) :
      Z ((physicalLevels L.sources true).level 0 j v) = (physicalLevels L.sources true).level 0 j v := by
    change (U) (O.occupied.map _) = _
    exact (congrArg (fun z => (U) z) ((L.clock P).occupiedTarget j v)).trans
      (marked_radial_placed L P j v radial)
  have hE : L.bank.head.adjoint (O.occupied.map.symm u) = emitted := by
    have he := adjoint_of_protected_head L.bank.head Z (emission_head_fixed L.bank Z hFix) pre
    have hz : Z.symm pre = O.occupied.map.symm u :=
      congrArg O.occupied.map.symm ((U).symm_apply_apply u)
    exact (congrArg (fun z => L.bank.head.adjoint z) hz).symm.trans he
  have hEb : L.bank.head.adjoint b = 0 := by
    rw [← hb]
    apply head_adjoint_zero
    exact (L.bank.targetSum (T.fixed.fixed b)).unique
      (hasSum_zero.congr_fun fun j =>
        RegisteredEmission.Reserve.radial_fixed (.marked T) L.sources true 0 j b)
  have hEw : L.bank.head.adjoint (shift q) = emitted := by
    rwa [hOrd, map_add, hEb, zero_add] at hE
  have hClock : PhysicalClockFactor.unitary (L.clock P) u = u :=
    (R).unitary_rest u (fun j => (((R).block j).active_zero_iff u).mp (hu j))
  have hYb : (RadialEmissionBank.factorUnitary L.bank).symm b = b :=
    (congrArg (RadialEmissionBank.factorUnitary L.bank).symm hb).symm.trans
      ((L.emission_fixed b).2.trans hb)
  rw [hClock, hOrd, map_add, hYb]
  have he : (QG.Scalar.Binding.BindingCompletion.unitary Y).symm (shift q) = emitted + ordinary :=
    (response_completion_inverse_split Y (shift q)).trans (congrArg (· + ordinary) hEw)
  change b + (QG.Scalar.Binding.BindingCompletion.unitary Y).symm (shift q) = _
  rw [he, ← add_assoc, hFixed]

/-- The inactive inverse has the two mixed graphs at incident order 23/15.
The head bounds are on the placed vector, and the shifts spend the inverse
placement estimate before using the first-energy bound. -/
theorem response_marked_inactive
    (strips : RegisteredHead.OnStrips x₀ n V)
    (band : HeadBand x₀ (fun j v => V (O.Q j v)) r)
    (radial : ∀ j v, (EmissionBanks.depthPatch x₀ (true, j) 0).reads v → V v = v)
    (hg : CompletionGrowth E Y)
    (hV : PowerOrderOn E (V).symm univ (23 / 15) 1)
    (hFixed : ∃ C ≥ (0 : ℝ), ∀ v y : completedHilbert.E,
      Graph ((E).power (23 / 15)) v y → RegisteredHead.Mixed c
        (T.fixed.fixed ((bind).symm v)) (C * ‖y‖))
    (hEmitted : ∃ C ≥ (0 : ℝ), ∀ v y : completedHilbert.E,
      Graph ((E).power (23 / 15)) v y → RegisteredHead.Mixed c (L.bank.head.adjoint v) (C * ‖y‖)) :
    ∃ K ≥ (0 : ℝ), ∀ v y : completedHilbert.E, Graph ((E).power (23 / 15)) v y →
      let u := (bind).symm ((V).symm v)
      let uRest := u - responseClockActive R u
      RegisteredHead.Mixed c ((RadialEmissionBank.factorUnitary L.bank).symm
        (O.occupied.map.symm (PhysicalClockFactor.unitary (L.clock P) uRest))) (K * ‖y‖) := by
  have hE : (E).nonnegative := (elementaryBoundary c).free.positive
  have hPlaced : HeadBand x₀ (fun j v => (U) (O.Q j v)) r := by
    refine ⟨band.lower, band.upper, band.lower_pos, band.lower_le_upper, ?_⟩
    intro j v
    change (E).P (QG.Scalar.Binding.MovingShiftGraph.kineticBand c band.lower band.upper (r j))
      (V ((bind) (O.Q j v))) = V ((bind) (O.Q j v))
    have hb : (bind) (O.Q j v) = O.Q j v :=
      RegisteredEmission.Reserve.binding_supported T (O.fixed j v) (O.scalar j v)
    have he := congrArg (fun z : completedHilbert.E => V z) hb
    exact (congrArg ((E).P (QG.Scalar.Binding.MovingShiftGraph.kineticBand c band.lower band.upper (r j))) he).trans
      ((band.fixes j v).trans he.symm)
  have hBand := active_band (L.clock P) (U) hPlaced
    (fun j v => marked_radial_placed L P j v radial)
  obtain ⟨C₀, hC₀, hPlace⟩ := response_initial_placed_inactive_power (x := x₀) R (U) hBand hE
    (show (0 : ℝ) ≤ 23 / 15 by norm_num)
  let I : Unitary completedHilbert completedHilbert := LinearIsometryEquiv.refl ℂ _
  have hI : PowerOrderOn E I.symm univ 1 1 := by
    refine ⟨1, zero_le_one, fun v _ y hy => ⟨y, ?_, by rw [one_mul]⟩⟩
    exact hy
  obtain ⟨Cs, hCs, hShift⟩ := response_initial_inactive_shift_graphs (x := x₀)
    completedSectors rfl c.quantum hE I (CutGrowth.binding T.chains) O.growth hg hI
  obtain ⟨Cv, hCv, hPlaceInv⟩ := hV
  obtain ⟨Cb, hCb, hFixed⟩ := hFixed
  obtain ⟨Ce, hCe, hEmitted⟩ := hEmitted
  refine ⟨(Cb + Ce + Cs * Cv) * C₀, by positivity, ?_⟩
  intro v y hy u uRest
  let pre := (U) uRest
  have hu : ∀ j, ((R).block j).activeProjection uRest = 0 := response_clock_inactive R u
  have hInv := marked_inactive_split L P strips radial uRest hu
  obtain ⟨q, hq, hqn⟩ := hPlace v y hy
  change Graph ((E).power (23 / 15)) pre q at hq
  obtain ⟨t, ht, htn⟩ := hPlaceInv pre (mem_univ _) q hq
  have hOrd : RegisteredHead.Mixed c
      (responseInverseShift Y (responseInverseShift X (responseInverseShift B₀ ((V).symm pre))))
      (Cs * ‖t‖) := hShift ((V).symm pre) t ht
  rw [hInv]
  refine (((hFixed pre q hq).add (hEmitted pre q hq)).add hOrd).mono ?_
  calc
    _ ≤ Cb * (C₀ * ‖y‖) + Ce * (C₀ * ‖y‖) + Cs * (Cv * (C₀ * ‖y‖)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hqn hCb) (mul_le_mul_of_nonneg_left hqn hCe))
        (mul_le_mul_of_nonneg_left (htn.trans (mul_le_mul_of_nonneg_left hqn hCv)) hCs)
    _ = _ := by ring

end QG.Scalar.Fields
