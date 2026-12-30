import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictExitContinuation

/-! Place the continuing signed fields through the original recoil keys
and compare their measured sections on the original installed range. -/

noncomputable section

open MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening Feed RecoilSpace fieldContinued)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictExitPacked

open PhysicalPolygonRead (Coefficients jointCut)
open PhysicalStrictExitContinuation (departedTerm departedStrongExitField
  departedStrongExitField_memLp fieldContinued_departed_L2_error lastSector_of_residual_window
  nativeOld windowCost)
open PhysicalStrictPlacedIncident (terminalRead terminalRead_norm_le)
open PhysicalStrictOrderedFrontier (Installed)
open PhysicalStrictOmission (HistoryAt)
open PhysicalStrictSectionGram (timedWordProjection)
open QG.Scalar.Evaporation.ClockFiniteColumns (BodyDim)
open QG.Scalar.Integration (PhysicalPolygonReadData)
open private transformMap coefficientTerm continuedMap coefficientMap coefficientMap_identity
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private masked masked_valid masked_bound masked_add masked_smul
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open private projection_apply_norm_le from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

set_option autoImplicit false
set_option maxHeartbeats 600000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {L : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f L F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}

local notation "Joint" => Lp x.H.E 2 (P.frame.μ.prod (volume : Measure Four))

variable (G : Feed p P) (K : PhysicalPolygonReadData P)

/-- Recoil Fourier transports a bounded read on the original time ×
space fibre by conjugation. When the original read depends on position,
the transported operator is defined on the whole recoil section. -/
def recoiledRead (T : RecoilSpace x.H →L[ℂ] RecoilSpace x.H) :
    RecoilSpace x.H →L[ℂ] RecoilSpace x.H :=
  G.recoil.fourier.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp G.recoil.fourier.symm.toLinearIsometry.toContinuousLinearMap)

/-- The conjugated read gives exactly the Fourier image of the
pre-recoil read, with no assumption of pointwise action in recoil. -/
theorem recoiledRead_apply (T : RecoilSpace x.H →L[ℂ] RecoilSpace x.H) (u : RecoilSpace x.H) :
    recoiledRead G T (G.recoil.fourier u) = G.recoil.fourier (T u) := by
  change G.recoil.fourier (T (G.recoil.fourier.symm (G.recoil.fourier u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Each signed branch uses the actual recoil transform and the radial
keys of the original packed slot. -/
def branchRead (z : Slot) (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (e : PartnerFrame.Signs) (d : Bool) : Joint →L[ℂ] Coefficients P :=
  PartnerEntry.scalarFourier e d •
    ∑ j, (coefficientTerm P z e j (hk j)).comp (transformMap G)

/-- The signed inputs have the original product L² norm for each sign. -/
def continuedRead (z : Slot) (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (u : PartnerFrame.Signs → Joint) : Coefficients P :=
  ∑ e : PartnerFrame.Signs, ∑ d : Bool, branchRead G z hk e d (u (e.1,d))

/-- The canonical slot read has an adjoint, so a proposed coefficient is
placed on the original slot by projecting it into the installed range. -/
def placeRead (z : Slot) : Coefficients P →L[ℂ] x.H.E :=
  (K.insertion.slotInsertion z).toContinuousLinearMap.comp
    (K.insertion.read z).toContinuousLinearMap.adjoint

/-- This coefficient placement does not enlarge the original norm. -/
theorem placeRead_norm_le (z : Slot) : ‖placeRead K z‖ ≤ 1 := by
  have h := (K.insertion.read z).norm_toContinuousLinearMap_le
  rw [← ContinuousLinearMap.adjoint.norm_map] at h
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul (K.insertion.slotInsertion z).norm_toContinuousLinearMap_le h
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Placing the read of an actual output gives precisely its canonical
physical slot projection. -/
theorem placeRead_view (z : Slot) (out : x.H.E) :
    placeRead K z (K.read.view z out) = K.read.part z out := by
  rw [← PhysicalOrderedSlotRealization.view_part K z out,
    PhysicalOrderedSlotRealization.part_eq_slotInsertion]
  let u := (K.insertion.put.toContinuousLinearMap.adjoint out) z
  change placeRead K z (K.read.view z (K.insertion.slotInsertion z u)) =
    K.insertion.slotInsertion z u
  have hview : K.read.view z (K.insertion.slotInsertion z u) = K.insertion.read z u :=
    PhysicalOrderedFocusedRange.view_slotInsertion K.insertion z u
  rw [hview]
  exact congrArg (K.insertion.slotInsertion z)
    (DFunLike.congr_fun (K.insertion.read z).adjoint_comp_self u)

/-- The joint continuation of the original feed produces the exact
canonical signed ordered coefficient on the original polygon measure. -/
theorem continuedRead_eq_view (z : Slot) (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (hcont : ∀ v : x.H.E, ∀ a : PartnerFrame.Signs,
      MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
        (P.frame.μ.prod volume))
    (v out : x.H.E)
    (ho : PhysicalPolygonResidualCoefficients.CoefficientIdentity G v z (K.read.view z out)) :
    continuedRead G z hk (fun a => (hcont v a).toLp
      (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)) = K.read.view z out := by
  apply PhysicalOrderedCoefficientMap.coefficientIdentity_unique G _ ho
  have hc : continuedRead G z hk (fun a => (hcont v a).toLp
      (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2)) =
        coefficientMap G z hcont hk v := by
    simp only [continuedRead, branchRead, coefficientMap, smul_apply,
      sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  rw [hc]
  exact coefficientMap_identity G z hcont hk v

/-- A signed continuation approximation is paid once by the bounded
recoil-key operators on the original product L² spaces. -/
theorem continuedRead_error_le (z : Slot) (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (u y : PartnerFrame.Signs → Joint) :
    ‖continuedRead G z hk u - continuedRead G z hk y‖ ≤
      ∑ e : PartnerFrame.Signs, ∑ d : Bool, ‖branchRead G z hk e d‖ * ‖u (e.1,d) - y (e.1,d)‖ := by
  unfold continuedRead
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [← map_sub]
  exact (branchRead G z hk e d).le_opNorm _

private theorem jointCut_norm_le {S : Set Four} (hS : MeasurableSet S) :
    ‖jointCut (x := x) (s := s) hS‖ ≤ 1 :=
  QG.Scalar.Scattering.norm_assembleFockOperator_le x.F
    (fun n v => masked (c := c) (s := s) S (x.F.wave n v))
    (fun n v => masked_valid hS (x.F.valid n v)) (fun n v => masked_bound hS (x.F.valid n v))
    (masked_add S) (masked_smul S) zero_le_one

variable {D : Allocation P.d} {J : Finset ℕ} {frame : Measure Mat3}
  {fibre : QG.Scalar.Evaporation.ClockTest → Hilbert} (I : Installed G K D J frame fibre)

/-- The physical charge, timed word and terminal test are applied
in the original order after packing. The same bound applies to
each of the seven tests with a contractive terminal put. -/
theorem section_error_of_continuedRead (j : QG.Scalar.Evaporation.ClockTest) (t : J)
    (i : HistoryAt I.frontier.family t) (a : Fin (BodyDim (Opening.d P) (J := J) I.start))
    (hput : ‖I.put j t‖ ≤ 1) (hk : ∀ j, MemLp (P.packed.key j) 2 volume)
    (u y : PartnerFrame.Signs → Joint)
    (hu : continuedRead G (I.slot t i a) hk u = K.read.view (I.slot t i a) (I.out t i a)) :
    let z := I.slot t i a
    let C := jointCut (s := s) (I.charge_measurable j t)
    let W := timedWordProjection (d := P.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
    let R := terminalRead I.frontier j t (I.terminal t) (I.put j t)
    ‖I.frontier.sections j t i a - R (W (C (placeRead K z (continuedRead G z hk y))))‖ ≤
      ∑ e : PartnerFrame.Signs, ∑ d : Bool, ‖branchRead G z hk e d‖ * ‖u (e.1,d) - y (e.1,d)‖ := by
  let z := I.slot t i a
  let C := jointCut (x := x) (s := s) (I.charge_measurable j t)
  let W := timedWordProjection (d := P.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
  let R := terminalRead I.frontier j t (I.terminal t) (I.put j t)
  have hp : placeRead K z (continuedRead G z hk u) = K.read.part z (I.out t i a) :=
    (congrArg (placeRead K z) hu).trans (placeRead_view K z _)
  change ‖I.frontier.sections j t i a - R (W (C (placeRead K z (continuedRead G z hk y))))‖ ≤ _
  erw [I.frontier_section_eq j t i a]
  change ‖R (W (C (K.read.part z (I.out t i a)))) -
    R (W (C (placeRead K z (continuedRead G z hk y))))‖ ≤ _
  rw [← hp, ← map_sub, ← map_sub, ← map_sub, ← map_sub]
  have hW := QG.Scalar.Evaporation.slotNumberProjection_project x I.harmonics P.d I.spacing_pos (I.modes j t)
    (fun q => I.words t i q.1 q.2.val)
  have hR := terminalRead_norm_le I.frontier j t (I.terminal t) (I.put j t) hput
  refine ((R.le_of_opNorm_le hR _).trans_eq (one_mul _)).trans ?_
  refine (projection_apply_norm_le W hW _).trans ?_
  refine ((C.le_of_opNorm_le (jointCut_norm_le (I.charge_measurable j t)) _).trans_eq (one_mul _)).trans ?_
  refine (((placeRead K z).le_of_opNorm_le (placeRead_norm_le K z) _).trans_eq (one_mul _)).trans ?_
  exact continuedRead_error_le G z hk u y

/-- Pack the original strong exit on the original polygon keys,
with the same signed synthesis as the actual continued field. -/
def strongExitRead (M : PhysicalPackedContinuationL2.MeasurableInputs G)
    (v : x.H.E) (axis : Fin 3) (outcome : Option ℕ)
    (hk : ∀ j, MemLp (P.packed.key j) 2 volume) : Coefficients P :=
  continuedRead G (.departed axis outcome) hk (fun e =>
    (departedStrongExitField_memLp G M v e axis outcome).toLp
      (departedStrongExitField G v e axis outcome))

/-- The native-window error propagates to the literal cut and terminal
read on a departed slot of the installed output. The windows may depend
on the active old column, time, frame and sign. The error cap is uniform.
The bound uses the product Haar × recoil measure before the keys, then
the original polygon measure and the installed terminal fibre. -/
theorem departedSection_error_of_native_window (j : QG.Scalar.Evaporation.ClockTest) (t : J)
    (i : HistoryAt I.frontier.family t) (a : Fin (BodyDim (Opening.d P) (J := J) I.start))
    (axis : Fin 3) (outcome : Option ℕ) (hz : I.slot t i a = .departed axis outcome)
    (M : PhysicalPackedContinuationL2.MeasurableInputs G)
    (hput : ‖I.put j t‖ ≤ 1) (hk : ∀ k, MemLp (P.packed.key k) 2 volume)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hwindow : ∀ e : PartnerFrame.Signs,
      ∀ᵐ q : Mat3 × Four ∂P.frame.μ.prod (volume : Measure Four),
      ∀ k : Fin P.orient, nativeOld G (G.bodies.axis I.start.val a) q.2 k ≠ 0 →
      let age := q.2.1 - opens s
      let v := QG.Canonical.BH.IdleLaw.seed G q.1 e k
      ∃ window : Finset ℤ, ∃ δ : ℝ,
        windowCost P.turn P.d age window δ (‖v‖ + ‖P.transport.out v‖) ≤ ε ∧
        ∀ l ∈ window,
          let n := ⌊age / period P.d⌋ + l
          0 ≤ n ∧
          ‖liveResidual P.transport.empty (P.transport.U^[n.toNat] v)‖ ≤ δ ∧
          ∀ m : ℕ, P.transport.U^[m]
            (P.transport.empty (P.transport.empty.toContinuousLinearMap.adjoint (P.transport.U^[n.toNat] v))) =
              P.transport.empty (P.walk.S^[m]
                (P.transport.empty.toContinuousLinearMap.adjoint (P.transport.U^[n.toNat] v)))) :
    let v := G.bodies.axis I.start.val a
    let z := Slot.departed axis outcome
    let C := jointCut (s := s) (I.charge_measurable j t)
    let W := timedWordProjection (d := P.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
    let R := terminalRead I.frontier j t (I.terminal t) (I.put j t)
    ‖I.frontier.sections j t i a - R (W (C (placeRead K z (strongExitRead G M v axis outcome hk))))‖ ≤
      (∑ e : PartnerFrame.Signs, ∑ d : Bool, ‖branchRead G z hk e d‖) *
        (‖G.place z none‖ * ε * ((∑ k, ‖G.old k‖) * ‖v‖)) := by
  let v := G.bodies.axis I.start.val a
  let z := I.slot t i a
  let C := jointCut (x := x) (s := s) (I.charge_measurable j t)
  let W := timedWordProjection (d := P.d) x I.harmonics I.spacing_pos (I.modes j t) (I.words t i)
  let R := terminalRead I.frontier j t (I.terminal t) (I.put j t)
  let hcont (v : x.H.E) (e : PartnerFrame.Signs) :=
    PhysicalPackedContinuationL2.fieldContinued_memLp G M v e z
  let u (e : PartnerFrame.Signs) : Joint := (hcont v e).toLp
    (fun q : Mat3 × Four => fieldContinued G v q.1 e z q.2)
  let y (e : PartnerFrame.Signs) : Joint :=
    (departedStrongExitField_memLp G M v e axis outcome).toLp
      (departedStrongExitField G v e axis outcome)
  have hu := continuedRead_eq_view G K z hk hcont v (I.out t i a) (I.ordered t i a)
  have hSection := section_error_of_continuedRead G K I j t i a hput hk u y hu
  change ‖I.frontier.sections j t i a -
    R (W (C (placeRead K z (continuedRead G z hk y))))‖ ≤ _ at hSection
  have hNative (e : PartnerFrame.Signs) :
      ‖u e - y e‖ ≤ ‖G.place (.departed axis outcome) none‖ * ε *
        ((∑ k, ‖G.old k‖) * ‖v‖) := by
    have hwin : ∀ᵐ q : Mat3 × Four ∂P.frame.μ.prod (volume : Measure Four), ∀ k,
        nativeOld G v q.2 k ≠ 0 →
        ‖P.transport.lastSector P.turn (q.2.1 - opens s) axis
          (QG.Canonical.BH.IdleLaw.seed G q.1 e k) -
          (if axis = 0 then P.transport.out (QG.Canonical.BH.IdleLaw.seed G q.1 e k) else 0)‖ ≤ ε := by
      filter_upwards [hwindow e] with q hq
      intro k hold
      obtain ⟨window, δ, hcost, hsamples⟩ := hq k hold
      exact (lastSector_of_residual_window P.transport P.shape (q.2.1 - opens s) axis window _
        δ (fun l hl => (hsamples l hl).1) (fun l hl => (hsamples l hl).2.2)
        (fun l hl => (hsamples l hl).2.1)).trans hcost
    have h := fieldContinued_departed_L2_error G v e axis outcome
      (fun q k => if axis = 0 then P.transport.out (QG.Canonical.BH.IdleLaw.seed G q.1 e k) else 0)
      hε (PhysicalPackedContinuationL2.fieldContinued_memLp G M v e (.departed axis outcome))
      (departedStrongExitField_memLp G M v e axis outcome) hwin
    have hU : u e = (PhysicalPackedContinuationL2.fieldContinued_memLp G M v e
        (.departed axis outcome)).toLp
          (fun q : Mat3 × Four => fieldContinued G v q.1 e (.departed axis outcome) q.2) := by
      simp only [u, z, hz]
    rw [hU]
    exact h
  have hPrice : (∑ e : PartnerFrame.Signs, ∑ d : Bool,
      ‖branchRead G z hk e d‖ * ‖u (e.1,d) - y (e.1,d)‖) ≤
      (∑ e : PartnerFrame.Signs, ∑ d : Bool, ‖branchRead G z hk e d‖) *
        (‖G.place (.departed axis outcome) none‖ * ε * ((∑ k, ‖G.old k‖) * ‖v‖)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (hNative (e.1,d)) (norm_nonneg (branchRead G z hk e d))
  simpa only [z, hz, strongExitRead, y] using hSection.trans hPrice

end QG.Scalar.Microscopic.PhysicalStrictExitPacked
