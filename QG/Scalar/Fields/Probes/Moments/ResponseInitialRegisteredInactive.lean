import QG.Scalar.Fields.Probes.Moments.ResponseInitialInactiveProjection
import QG.Scalar.Fields.Probes.Moments.ResponseInitialInactiveShifts

/-! The actual inactive-clock inverse on the registered boundary. -/

noncomputable section
open Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral QG.Boson QG.Witness
open QG.Approximation
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration
open QG.Scalar.Binding.MovingShiftGraph (HeadBand)
open QG.Scalar.Binding.BindingCompletion (operator_fixed unitaryOp_eq)
open RadialEmissionBank (physicalLevels physicalLevel_reads)
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock
open private late_eq from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalInstallation
open private emission_head_fixed from QG.Scalar.Integration.Placement.RegisteredPlacedHeads

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O) (P : PrincipalFactors c)

local notation "x₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "V" => P.placement.map
local notation "A" => QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart
local notation "B₀" => QG.Scalar.Binding.BindingChainAssembly.completionData A
local notation "M" => QG.Scalar.Binding.OccupiedColumn.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart
set_option quotPrecheck false in
local notation "X" => QG.Scalar.Binding.MovingCompletion.completion (M).completion
local notation "Y" => RadialEmissionBank.completion L.bank
local notation "R" => PhysicalClockFactor.blocks (L.clock P)
set_option quotPrecheck false in
local notation "U" => (QG.Scalar.Binding.PhysicalBindingFactor.bind D).map.trans V

private theorem adjoint_of_protected_head {H : Hilbert} (T : Op H) (W : Unitary H H)
    (h : unitaryOp W * T = T) (v : H.E) :
    T.adjoint (W.symm v) = T.adjoint v := by
  have h' := congrArg star h
  have hW : star (unitaryOp W) = unitaryOp W.symm := W.adjoint_eq_symm
  rw [star_mul, hW, star_eq_adjoint] at h'
  exact DFunLike.congr_fun h' v

private theorem head_adjoint_zero {H : Hilbert} (T : Op H) {v : H.E}
    (h : (T * T.adjoint) v = 0) : T.adjoint v = 0 := by
  have he := T.adjoint_inner_left (T.adjoint v) v
  change ⟪T.adjoint v, T.adjoint v⟫_ℂ = ⟪v, (T * T.adjoint) v⟫_ℂ at he
  rw [h, inner_zero_right] at he
  exact inner_self_eq_zero.mp he

private theorem occupied_head_zero (v : completedHilbert.E) (h : ∀ j, O.Q j v = 0) :
    (X).head.adjoint v = 0 := by
  apply head_adjoint_zero
  exact ((M).completion.lateSum v).unique (hasSum_zero.congr_fun fun j => by
    change (M).late.level 0 j v = 0
    exact (DFunLike.congr_fun (late_eq M j) v).trans (h j))

private theorem late_zero_on_fixed (v : (x₀).H.E) (j : ℕ) :
    O.Q j (D.fixed.fixed v) = 0 := by
  let F : Op completedHilbert := D.fixed.fixed
  let Q : Op completedHilbert := O.Q j
  have hQ : star Q = Q := (O.project j).isSelfAdjoint.star_eq
  have hF : star F = F := (B₀).project.isSelfAdjoint.star_eq
  have hzero : F * Q = 0 := ContinuousLinearMap.ext (O.fixed j)
  have hz := congrArg star hzero
  rw [star_mul, hQ, hF, star_zero] at hz
  exact DFunLike.congr_fun hz v

private theorem emission_head_zero_on_fixed (v : completedHilbert.E) :
    L.bank.head.adjoint (D.fixed.fixed v) = 0 := by
  apply head_adjoint_zero
  exact (L.bank.targetSum (D.fixed.fixed v)).unique
    (hasSum_zero.congr_fun fun j => RegisteredEmission.radial_fixed D L.sources true 0 j v)

private theorem binding_radial_placed (j : ℕ) (v : completedHilbert.E)
    (radial : ∀ j v, (EmissionBanks.depthPatch x₀ (true, j) 0).reads v → V v = v) :
    (U) ((physicalLevels L.sources true).level 0 j v) = (physicalLevels L.sources true).level 0 j v := by
  have hb := RegisteredEmission.binding_radial D L.sources true 0 j v
  exact (congrArg (fun z => V z) hb).trans
    (radial j _ (physicalLevel_reads L.sources true 0 j v))

/-- The inactive input has no occupied-head inverse. The other two
head outputs and the ordinary shifts are read on the literal placed
complement of the complete two-column projection. -/
theorem response_initial_registered_inactive_split
    (strips : RegisteredHead.OnStrips x₀ n V)
    (radial : ∀ j v, (EmissionBanks.depthPatch x₀ (true, j) 0).reads v → V v = v)
    (u : completedHilbert.E) (hu : ∀ j, ((R).block j).activeProjection u = 0) :
    let pre := (U) u
    let b := (B₀).head.adjoint pre
    let e := L.bank.head.adjoint pre
    let w := responseInverseShift Y (responseInverseShift X (responseInverseShift B₀ ((V).symm pre)))
    (RadialEmissionBank.factorUnitary L.bank).symm (O.occupied.map.symm
      (PhysicalClockFactor.unitary (L.clock P) u)) = b + e + w := by
  intro pre b e w
  let Z := O.occupied.map.trans U
  have hB : (B₀).head.adjoint ((V).symm pre) = b :=
    adjoint_of_protected_head _ _ (RegisteredHead.head_fixed A strips) pre
  have hb : D.fixed.fixed b = b := response_completion_inverse_head_fixed B₀ pre
  have hBind : u = b + responseInverseShift B₀ ((V).symm pre) := by
    have h := response_completion_inverse_split B₀ ((V).symm pre)
    rw [hB] at h
    let bind : Unitary completedHilbert completedHilbert := (QG.Scalar.Binding.PhysicalBindingFactor.bind D).map
    let place : Unitary completedHilbert completedHilbert := V
    have hp : place.symm pre = bind u := place.symm_apply_apply (bind u)
    have hCancel : (QG.Scalar.Binding.BindingCompletion.unitary B₀).symm ((V).symm pre) = u :=
      (congrArg bind.symm hp).trans (bind.symm_apply_apply u)
    exact hCancel.symm.trans h
  have hQ (j : ℕ) : O.Q j u = 0 :=
    (((R).block j).active_zero_iff u).mp (hu j) |>.1
  have hX : (X).head.adjoint u = 0 := occupied_head_zero (O := O) u hQ
  have hXb : (X).head.adjoint b = 0 := by
    apply occupied_head_zero (O := O)
    intro j
    rw [← hb]
    exact late_zero_on_fixed (O := O) b j
  have hOrd : O.occupied.map.symm u = b + responseInverseShift X
      (responseInverseShift B₀ ((V).symm pre)) := by
    let Aₓ : QG.Scalar.Binding.BindingCompletion.Data completedHilbert := X
    let shift := responseInverseShift Aₓ
    let q : completedHilbert.E := responseInverseShift B₀ ((V).symm pre)
    let b' : completedHilbert.E := b
    change O.occupied.map.symm u = b' + shift q
    have h₀ : O.occupied.map.symm u = shift u :=
      (response_completion_inverse_split Aₓ u).trans (by rw [show Aₓ.head.adjoint u = 0 from hX, zero_add])
    have h₁ : shift b' = b' := by
      have he := response_completion_inverse_split Aₓ b
      rw [show Aₓ.head.adjoint b = 0 from hXb, zero_add] at he
      have hb' : O.occupied.map.symm b = b :=
        (congrArg O.occupied.map.symm hb).symm.trans ((O.occupied_fixed b).2.trans hb)
      exact he.symm.trans hb'
    calc
      _ = shift u := h₀
      _ = shift (b' + q) := congrArg shift hBind
      _ = b' + shift q := (map_add shift b' q).trans (congrArg (fun z => z + shift q) h₁)
  have hFix (j : ℕ) (v : completedHilbert.E) :
      Z ((physicalLevels L.sources true).level 0 j v) = (physicalLevels L.sources true).level 0 j v := by
    change (U) (O.occupied.map _) = _
    exact (congrArg (fun z => (U) z) ((L.clock P).occupiedTarget j v)).trans
      (binding_radial_placed L P j v radial)
  have hE : L.bank.head.adjoint (O.occupied.map.symm u) = e := by
    have he := adjoint_of_protected_head L.bank.head Z (emission_head_fixed L.bank Z hFix) pre
    have hz : Z.symm pre = O.occupied.map.symm u := by
      change O.occupied.map.symm ((U).symm ((U) u)) = _
      exact congrArg O.occupied.map.symm ((U).symm_apply_apply u)
    exact (congrArg (fun z => L.bank.head.adjoint z) hz).symm.trans he
  have hEb : L.bank.head.adjoint b = 0 := by
    rw [← hb]
    exact emission_head_zero_on_fixed L b
  have hEw : L.bank.head.adjoint (responseInverseShift X
      (responseInverseShift B₀ ((V).symm pre))) = e := by
    rwa [hOrd, map_add, hEb, zero_add] at hE
  have hClock : PhysicalClockFactor.unitary (L.clock P) u = u :=
    ((R).unitary_rest u (fun j => (((R).block j).active_zero_iff u).mp (hu j)))
  have hYb : (RadialEmissionBank.factorUnitary L.bank).symm b = b := by
    simpa only [hb] using (L.emission_fixed b).2
  rw [hClock, hOrd, map_add, hYb]
  change b + (QG.Scalar.Binding.BindingCompletion.unitary Y).symm _ = _
  let q := responseInverseShift X (responseInverseShift B₀ ((V).symm pre))
  have he : (QG.Scalar.Binding.BindingCompletion.unitary Y).symm q = e + w :=
    (response_completion_inverse_split Y q).trans (congrArg (· + w) hEw)
  exact (congrArg (b + ·) he).trans (add_assoc b e w).symm

variable {axes : WeightedAxes} {a : ℕ → ℕ}
    (H : L.Bounds) (p : CutPlan (L.family H P).finalLaws axes a) (o : OperatingData completedHilbert)

local notation "x" => finalCut (L.family H P) p o
local notation "f" => registeredFactors (L.family H P) p o

/-- Uniform graph price on the registered inactive component. The
emission head has its half-energy graph with the same incident price.
Its clipped graph is a separate physical row estimate. -/
theorem response_initial_registered_inactive_graphs
    (S : Sectors completedHilbert) (hF : (x).F = S.fock c.hbar) (hh : 0 < c.hbar)
    (strips : RegisteredHead.OnStrips x₀ n V)
    (band : HeadBand x₀ (fun j v => V (O.Q j v)) r)
    (radial : ∀ j v, (EmissionBanks.depthPatch x₀ (true, j) 0).reads v → V v = v)
    (hV : PowerOrderOn (x₀).F.energy (V).symm univ 1 1)
    (hg : CompletionGrowth (x₀).F.energy Y) :
    ∃ K ≥ (0 : ℝ), ∀ (v y : completedHilbert.E),
      let pre := (f).regular.symm ((f).particle.symm v)
      let u : (x₀).H.E := (f).binding.symm ((f).placement.symm pre)
      let uRest := u - responseClockActive R u
      let preRest := (U) uRest
      let fixed := (B₀).head.adjoint preRest
      let emitted := L.bank.head.adjoint preRest
      let ordinary := responseInverseShift Y
        (responseInverseShift X (responseInverseShift B₀ ((V).symm preRest)))
      Graph ((x).F.energy.power (23/15)) pre y →
      (f).emission.symm ((f).occupied.symm ((f).clockRotation uRest)) =
        fixed + emitted + ordinary ∧
      fixed = D.fixed.fixed ((f).binding.symm preRest) ∧
      (∃ q, Graph ((x).F.energy.power (23/15)) preRest q ∧ ‖q‖ ≤ K * ‖y‖) ∧
      ∃ z m e, Graph ((S.fock c.hbar).energy.power (1/2)) ordinary z ∧
        ResponseMomentGraph S 2 ordinary m ∧
        Graph ((S.fock c.hbar).energy.power (1/2)) emitted e ∧
        ‖z‖ + ‖m‖ + ‖e‖ ≤ K * ‖y‖ := by
  have hF₀ : (x₀).F = S.fock c.hbar := hF
  have hE : (x₀).F.energy.nonnegative := (elementaryBoundary c).free.positive
  have hPlaced : HeadBand x₀ (fun j v => (U) (O.Q j v)) r := by
    refine ⟨band.lower, band.upper, band.lower_pos, band.lower_le_upper, ?_⟩
    intro j v
    change (x₀).F.energy.P (QG.Scalar.Binding.MovingShiftGraph.kineticBand c band.lower band.upper (r j))
      (V ((QG.Scalar.Binding.PhysicalBindingFactor.bind D).map (O.Q j v))) = _
    have hb : (QG.Scalar.Binding.PhysicalBindingFactor.bind D).map (O.Q j v) = O.Q j v :=
      RegisteredEmission.binding_supported D (O.fixed j v) (O.scalar j v)
    have he : (U) (O.Q j v) = V (O.Q j v) := congrArg (fun z => V z) hb
    exact (congrArg ((x₀).F.energy.P (QG.Scalar.Binding.MovingShiftGraph.kineticBand c band.lower band.upper (r j))) he).trans
      ((band.fixes j v).trans he.symm)
  have hBand := active_band (L.clock P) (U) hPlaced
    (fun j v => binding_radial_placed L P j v radial)
  obtain ⟨C₁, hC₁, hP⟩ := response_initial_placed_inactive_power R (U) hBand hE
    (show (0 : ℝ) ≤ 23/15 by norm_num)
  obtain ⟨C₂, hC₂, hShift⟩ := response_initial_inactive_shift_graphs S hF₀ hh hE V
    (CutGrowth.binding A) O.growth hg hV
  have hRise := hg.rise.raised_op hE (show (0 : ℝ) ≤ 1/2 by norm_num)
  obtain ⟨C₃, hC₃, hHead⟩ := hRise
  refine ⟨(1 + C₂ + C₃) * C₁, by positivity, ?_⟩
  intro v y pre u uRest preRest fixed emitted ordinary hy
  have hu : ∀ j, ((R).block j).activeProjection uRest = 0 := response_clock_inactive R u
  have hInv : (f).emission.symm ((f).occupied.symm ((f).clockRotation uRest)) =
      fixed + emitted + ordinary :=
    response_initial_registered_inactive_split L P strips radial uRest hu
  have hFixed : fixed = D.fixed.fixed ((f).binding.symm preRest) := by
    let b : Unitary completedHilbert completedHilbert := (f).binding
    have h : unitaryOp b * (show Op completedHilbert from D.fixed.fixed) = (B₀).head := by
      change unitaryOp (QG.Scalar.Binding.BindingCompletion.unitary B₀) * (B₀).fixed = (B₀).head
      rw [unitaryOp_eq, operator_fixed]
    have hs : star (unitaryOp b) = unitaryOp b.symm := b.adjoint_eq_symm
    have hf := congrArg star h
    have hP : star (show Op completedHilbert from D.fixed.fixed) = D.fixed.fixed :=
      (B₀).project.isSelfAdjoint.star_eq
    rw [star_mul, hP, hs] at hf
    exact (DFunLike.congr_fun hf preRest).symm
  obtain ⟨q, hq, hqn⟩ := hP pre y hy
  have h1 := powerMono hE (by norm_num : (1 : ℝ) ≤ 23/15) hq
  obtain ⟨t, ht, htn⟩ := h1
  obtain ⟨z, m, hz, hm, hzm⟩ := hShift preRest t ht
  have hToHalf : lateInverseOrder (1/2 : ℝ) ≤ 23/15 := by
    norm_num [lateInverseOrder]
  obtain ⟨j, hj, hjn⟩ := powerMono hE hToHalf hq
  obtain ⟨e, he, hen⟩ := hHead preRest (mem_univ _) j hj
  rw [hF₀] at he
  refine ⟨hInv, hFixed, ⟨q, hq, hqn.trans ?_⟩, z, m, e, hz, hm, he, ?_⟩
  · have hn : 1 ≤ 1 + C₂ + C₃ := by linarith
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn hC₁) (norm_nonneg y))
  · calc
      ‖z‖ + ‖m‖ + ‖e‖ ≤ C₂ * ‖t‖ + C₃ * ‖j‖ := add_le_add hzm hen
      _ ≤ C₂ * (C₁ * ‖y‖) + C₃ * (C₁ * ‖y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (htn.trans hqn) hC₂)
          (mul_le_mul_of_nonneg_left (hjn.trans hqn) hC₃)
      _ ≤ (1 + C₂ + C₃) * C₁ * ‖y‖ := by
        have h := mul_nonneg hC₁ (norm_nonneg y)
        linarith only [h, show (1 + C₂ + C₃) * C₁ * ‖y‖ =
          C₁ * ‖y‖ + C₂ * (C₁ * ‖y‖) + C₃ * (C₁ * ‖y‖) by ring]

end QG.Scalar.Fields
