import QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
import QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredInactive
import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeEntrance
import QG.Scalar.Fields.Probes.Moments.ResponsePhysicalCoverage

/-! Same-order ordinary energy on the literal first wait and probe. -/

noncomputable section

namespace QG.Scalar.Fields

open Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Integration QG.Scalar.Microscopic QG.Witness QG.Approximation
open private graphBound_apply from QG.Scalar.Integration.Placement.RelativeOrders
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private active_band from QG.Scalar.Integration.Placement.RegisteredPlacedClock
open private binding_radial_placed from QG.Scalar.Fields.Probes.Moments.ResponseInitialRegisteredInactive

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}

/-- The physical fixed probe on the actual cut preserves every order in
`[0, 2]`, on the full maximal shifted energy graph at fixed positive scale. -/
theorem response_literal_probe_fractional_cut_price (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (label : Label) {L p : ℝ} (hL : 0 < L)
    (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    PowerOrderOn (S.fock c.hbar).energy
      ((x.J.trans (w.W (responseProbe L (amplitude c.hbar label)))).trans x.J.symm)
      univ p p := by
  apply powerOrderOn_of_higher (S.energyScale c.quantum).nonnegative hp hp2
  obtain ⟨C, hC, h⟩ := response_literal_probe_cut_price w a S B hx label hL
    (show 0 < (2 : ℕ) by decide)
  refine ⟨C, zero_le_one.trans hC, fun v _ y hy => ?_⟩
  have hIn : Graph ((S.fock c.hbar).energy.power (2 : ℕ)) (x.J.symm (x.J v)) y := by
    simpa only [Nat.cast_ofNat, x.J.symm_apply_apply] using hy
  simpa only [LinearIsometryEquiv.trans_apply, Nat.cast_ofNat] using h (x.J v) y hIn

/-- The complementary shifts in an installed inverse completion preserve
every nonnegative order on the full ordinary energy graph. -/
theorem response_inverse_shift_power {H : Hilbert} {E : Spectrum H}
    {D : QG.Scalar.Binding.BindingCompletion.Data H} (hD : CompletionGrowth E D)
    (hE : E.nonnegative) {p : ℝ} (hp : 0 ≤ p) :
    PowerOrderOn E (responseInverseShift D) univ p p := by
  have hShift : CutGrowth E (responseInverseShift D) 1 :=
    hD.first.1.after hD.second.2 zero_le_one
  simpa only [one_mul] using hShift.power hE zero_lt_one hp

section Installed

variable {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O) (P : PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "V" => P.placement.map
set_option quotPrecheck false in
local notation "U" => (QG.Scalar.Binding.PhysicalBindingFactor.bind D).map.trans V
local notation "R" => PhysicalClockFactor.blocks (L.clock P)
local notation "B₀" => QG.Scalar.Binding.BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart
set_option quotPrecheck false in
local notation "X" => QG.Scalar.Binding.MovingCompletion.completion
  (QG.Scalar.Binding.OccupiedColumn.shifts D O.analyse O.budget O.heads O.actions O.covariance O.lateApart).completion
local notation "Y" => RadialEmissionBank.completion L.bank

/-- The placed inactive range keeps both clock legs removed. -/
def responsePlacedInactive (v : completedHilbert.E) : completedHilbert.E :=
  let u : (X₀).H.E := (U).symm v
  U (u - responseClockActive R u)

/-- The ordinary term in the existing inactive inverse decomposition. -/
def responseRegisteredOrdinary (v : completedHilbert.E) : completedHilbert.E :=
  responseInverseShift Y (responseInverseShift X
    (responseInverseShift (QG.Scalar.Binding.BindingChainAssembly.completionData B₀)
      ((V).symm (responsePlacedInactive L P v))))

/-- The exact ordinary summand of the inactive inverse preserves the
critical order if inverse placement preserves that order on the
placed inactive range. The active projection is the full two-leg clock
projection and the summand uses all three installed complementary shifts. -/
theorem response_registered_inactive_ordinary_power
    (band : QG.Scalar.Binding.MovingShiftGraph.HeadBand X₀ (fun j v => V (O.Q j v)) r)
    (radial : ∀ j v, (EmissionBanks.depthPatch X₀ (true, j) 0).reads v → V v = v)
    (hg : CompletionGrowth (X₀).F.energy Y)
    (hV : PowerOrderOn (X₀).F.energy (V).symm
      (range (responsePlacedInactive L P)) (23/15) (23/15)) :
    PowerOrderOn (X₀).F.energy (responseRegisteredOrdinary L P) univ (23/15) (23/15) := by
  have hE : (X₀).F.energy.nonnegative := (elementaryBoundary c).free.positive
  have hp : (0 : ℝ) ≤ 23/15 := by norm_num
  have hPlaced : QG.Scalar.Binding.MovingShiftGraph.HeadBand X₀ (fun j v => U (O.Q j v)) r := by
    refine ⟨band.lower, band.upper, band.lower_pos, band.lower_le_upper, ?_⟩
    intro j v
    change (X₀).F.energy.P (QG.Scalar.Binding.MovingShiftGraph.kineticBand c band.lower band.upper (r j))
      (V ((QG.Scalar.Binding.PhysicalBindingFactor.bind D).map (O.Q j v))) = _
    have hb : (QG.Scalar.Binding.PhysicalBindingFactor.bind D).map (O.Q j v) = O.Q j v :=
      RegisteredEmission.binding_supported D (O.fixed j v) (O.scalar j v)
    have he : (U) (O.Q j v) = V (O.Q j v) := congrArg (fun z => V z) hb
    exact (congrArg ((X₀).F.energy.P (QG.Scalar.Binding.MovingShiftGraph.kineticBand c band.lower band.upper (r j))) he).trans
      ((band.fixes j v).trans he.symm)
  have hBand := active_band (L.clock P) U hPlaced
    (fun j v => binding_radial_placed L P j v radial)
  obtain ⟨A, hA, hP⟩ := response_initial_placed_inactive_power R U hBand hE hp
  obtain ⟨B, hB, hPlace⟩ := hV
  obtain ⟨C, hC, hBinding⟩ := response_inverse_shift_power (CutGrowth.binding B₀) hE hp
  obtain ⟨M, hM, hOccupied⟩ := response_inverse_shift_power O.growth hE hp
  obtain ⟨N, hN, hEmission⟩ := response_inverse_shift_power hg hE hp
  refine ⟨N * (M * (C * (B * A))), by positivity, fun v _ y hy => ?_⟩
  have h₁ := graphBound_apply hB hPlace ⟨v, rfl⟩ (hP v y hy)
  have h₂ := graphBound_apply hC hBinding (mem_univ _) h₁
  have h₃ := graphBound_apply hM hOccupied (mem_univ _) h₂
  have h₄ := graphBound_apply hN hEmission (mem_univ _) h₃
  obtain ⟨z, hz, hb⟩ := h₄
  refine ⟨z, ?_, ?_⟩
  · exact hz
  · simpa only [mul_assoc] using hb

/-- The literal final-cut return is the active clock contribution plus the
two inactive head terms and the ordinary complementary shift term. -/
theorem response_registered_wait_ordinary_split
    (H : L.Bounds) {axes : WeightedAxes} {m : ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)
    (strips : RegisteredHead.OnStrips X₀ n V)
    (radial : ∀ j v, (EmissionBanks.depthPatch X₀ (true, j) 0).reads v → V v = v)
    (t : ℝ) (v : completedHilbert.E) :
    let x := finalCut (L.family H P) p o
    let f := registeredFactors (L.family H P) p o
    let pre := P.regular.map.symm (P.radial.map.symm (x.F.free t v))
    let u : (X₀).H.E := (U).symm pre
    let active := responseClockActive R u
    let W : Unitary completedHilbert completedHilbert :=
      (f.clockRotation.trans f.occupied.symm).trans f.emission.symm
    (show completedHilbert.E from x.J.symm (x.wait t (x.energyMap.symm v))) =
      W active + ((show completedHilbert.E from (QG.Scalar.Binding.BindingChainAssembly.completionData B₀).head.adjoint
        (responsePlacedInactive L P pre)) + (show completedHilbert.E from L.bank.head.adjoint (responsePlacedInactive L P pre)) +
        responseRegisteredOrdinary L P pre) := by
  intro x f pre u active W
  have h : Assigned x f :=
    ((L.family H P).finalLaws.registeredAssignment p o f rfl rfl).1.2.2
  have he : x.wait t (x.energyMap.symm v) = x.energyMap.symm (x.F.free t v) := by
    apply x.energyMap.injective
    rw [energyMap_wait, LinearIsometryEquiv.apply_symm_apply]
    exact (x.energyMap.apply_symm_apply (x.F.free t v)).symm
  have hLiteral : x.J.symm (x.wait t (x.energyMap.symm v)) = W u := by
    rw [he, response_assigned_initial_cut_eq h, response_assigned_wait_return_particle_cancel h]; rfl
  have hInactive := response_initial_registered_inactive_split L P strips radial
    (u - active) (response_clock_inactive R u)
  have hRest : W (u - active) = (show completedHilbert.E from (QG.Scalar.Binding.BindingChainAssembly.completionData B₀).head.adjoint
      (responsePlacedInactive L P pre)) + (show completedHilbert.E from L.bank.head.adjoint (responsePlacedInactive L P pre)) +
      responseRegisteredOrdinary L P pre := hInactive
  rw [hLiteral, ← hRest, ← map_add, add_sub_cancel]

end Installed

/-- The forward identifications at both registered cuts take the
original cut graph to the original free spectral graph at the same order. -/
theorem response_registered_forward_spectral_power
    {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m k : ℕ → ℕ}
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (o s : OperatingData completedHilbert) (g : RegisteredLateGrowth F) {e : ℝ} (he : 0 ≤ e)
    {packets : Packets (finalCut F p o)} {collisionData : CollisionData}
    (radial : QG.Canonical.RadialProduct.Data packets collisionData (registeredFactors F p o))
    {out : Bool} (hRadial : radial.EndGraphBounds out)
    (hRegular : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.regular.map univ e e)
    (hPlacement : PowerOrderOn (elementaryBoundary c).boundary.fock.energy F.placement.map univ e e) :
    let xf := finalCut F p o
    let xs := stoppedCut F q s
    PowerOrderOn xf.F.energy (xf.J.trans xf.energyMap) univ e e ∧
      PowerOrderOn xs.F.energy (xs.J.trans xs.energyMap) univ e e := by
  let xf := finalCut F p o
  let xs := stoppedCut F q s
  obtain ⟨⟨A, hA, hForward⟩, ⟨B, hB, hStopped⟩⟩ :=
    g.forward p q o s he (registeredRadialProduct_power F p o radial hRadial he).1
      hRegular hPlacement
  refine ⟨⟨A, hA, fun v _ y hy => ?_⟩, ⟨B, hB, fun v _ y hy => ?_⟩⟩
  · exact (transportBound (MapLaws.energyTransport F.maps) e (xf.J v) (A * ‖y‖)).mp
      (hForward v y hy)
  · exact (transportBound (MapLaws.energyTransport F.stopMaps) e (xs.J v) (B * ‖y‖)).mp
      (hStopped v y hy)

/-- Carry the ordinary inverse summand of the first signed wait through the
literal fixed probe. The entrance may be the paid initial spectral entrance.
The estimate is uniform in the signed date and the incident vector. -/
theorem response_ordinary_first_wait_probe (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (label : Label) {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23/15)) u y →
      x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hRadial : PowerOrderOn x.F.energy f.radial.symm univ (23/15) (23/15))
    (hRegular : PowerOrderOn x.F.energy f.regular.symm univ (23/15) (23/15))
    {ordinary : x.H.E → x.H.E}
    (hOrdinary : PowerOrderOn x.F.energy ordinary univ (23/15) (23/15)) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (u y : x.H.E), Graph (x.F.energy.power (23/15)) u y →
      let v := x.energyMap (x.F.scaling L u)
      let pre := f.regular.symm (f.radial.symm (x.F.free t v))
      let probe := w.W (responseProbe L (amplitude c.hbar label))
      x.F.energy.graphBound (23/15) (x.J.symm (probe (x.J (ordinary pre)))) (C * ‖y‖) := by
  obtain ⟨A, hA, hPre⟩ := response_assigned_wait_return_preGraph h hRadial hRegular
  obtain ⟨M, hM, hO⟩ := hOrdinary
  have hProbe := response_literal_probe_fractional_cut_price w a S B hx label hL
    (show (0 : ℝ) ≤ 23/15 by norm_num) (show (23/15 : ℝ) ≤ 2 by norm_num)
  rw [← hF] at hProbe
  obtain ⟨B, hB, hP⟩ := hProbe
  refine ⟨B * (M * (A * K)), by positivity, fun t u y hy => ?_⟩
  obtain ⟨z, hz, hzn⟩ := hEntry u y hy
  obtain ⟨m, hm, hmn⟩ := hPre t _ _ hz
  rw [response_assigned_wait_return_particle_cancel h] at hm
  have hPre' : x.F.energy.graphBound (23/15)
      (f.regular.symm (f.radial.symm (x.F.free t (x.energyMap (x.F.scaling L u)))))
      (A * (K * ‖y‖)) :=
    ⟨m, hm, hmn.trans (mul_le_mul_of_nonneg_left hzn hA)⟩
  have hOrd := graphBound_apply hM hO (mem_univ _) hPre'
  have hOut := graphBound_apply hB hP (mem_univ _) hOrd
  simpa only [mul_assoc, LinearIsometryEquiv.trans_apply] using hOut

/-- A chosen measurable event can be read on the ordinary probe summand
in spectral coordinates. Its projection contracts the critical graph, so
the literal second signed wait consumes the original input price. -/
theorem response_ordinary_probe_event_return (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {T : Type} [MeasurableSpace T] (A : SpinShellObservable T) {event : Set T}
    (hEvent : MeasurableSet event)
    (hForward : PowerOrderOn x.F.energy (x.J.trans x.energyMap) univ (23/15) (23/15))
    {M : ℝ} (hM : 0 ≤ M)
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23/15)) v y →
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1/2)) (x.J.symm (x.wait t (x.energyMap.symm v))) z ∧
        ResponseMomentGraph S 2 (x.J.symm (x.wait t (x.energyMap.symm v))) m ∧
        ‖z‖ + ‖m‖ ≤ M * ‖y‖) :
    ∃ C ≥ (0 : ℝ), ∀ (t : ℝ) (v : x.H.E) {N : ℝ},
      x.F.energy.graphBound (23/15) v N →
      let e := (A.spectral S).P event (x.energyMap (x.J v))
      let z := x.J.symm (x.wait t (x.energyMap.symm e))
      ∃ y m, Graph ((S.fock c.hbar).energy.power (1/2)) z y ∧
        ResponseMomentGraph S 2 z m ∧ ‖y‖ + ‖m‖ ≤ C * N := by
  obtain ⟨F, hF₀, hOut⟩ := hForward
  refine ⟨M * F, mul_nonneg hM hF₀, fun t v N hv => ?_⟩
  have hSpectral := graphBound_apply hF₀ hOut (mem_univ _) hv
  rw [hF] at hSpectral
  obtain ⟨z, hz, hzn⟩ := A.energy_graphBound S hEvent hSpectral
  rw [← hF] at hz
  obtain ⟨y, m, hy, hm, hb⟩ := hReturn t _ z hz
  exact ⟨y, m, hy, hm, hb.trans ((mul_le_mul_of_nonneg_left hzn hM).trans_eq (mul_assoc _ _ _).symm)⟩

end QG.Scalar.Fields
