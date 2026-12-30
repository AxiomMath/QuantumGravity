import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
import QG.Scalar.Measurements.Survey.Apparatus.PilotSelectedReciprocalAngularFrame

/-! The predicted diamond covers the original grazing supports, and the
registered selected tensors supply the matched Einstein compression jets. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Boson.Labels Canonical Canonical.Stations Canonical.StationSources
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.Stations (Record frequency)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingScale_data from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingVariation
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}

/-- At either grazing endpoint all closed powered dates are strictly inside
the regular future interval of the actual predicted singleton. -/
theorem pilotGrazing_poweredDates {i : Fin 6} {r : Record} {y p : ℝ → Space3}
    {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) :
    Canonical.Regular e [(P.z (T.predict i r).val, P.time)] ∧
      ∀ side, bumpDates u (date side) ⊆ Ioo 0 P.time := by
  have hPrior := P.future.2 _ (T.predict i r).property
  have hDate : P.time ∈ (P.D (T.predict i r).val).slab :=
    hPrior ⟨P.future.1.le, le_rfl⟩
  have hStage := (grazingScale_data i r site).1
  have hFirst : (0 : Fin 6) < i := by
    change 0 < i.val
    omega
  have hOpen : 0 < (T.arms i r).start := by
    exact (T.limits.1.trans (T.limits.2.2 0 r).1).trans_lt
      ((T.arms 0 r).forward.trans_le (T.schedule r 0 i hFirst))
  have hClose := (T.limits.2.2 i r).2.1.trans_lt T.limits.2.1
  refine ⟨(P.D (T.predict i r).val).regular.2.2.2.2.2.2.2 _ hDate, ?_⟩
  intro side t ht
  have hPowered := ((grazingWindow_data T i r site).1 side).2.1 ht
  exact ⟨hOpen.trans_le hPowered.1, hPowered.2.trans_lt hClose⟩

/-- The literal grazing frequency upper bound already has the exponent
used by the six-stage allowance. -/
theorem pilotGrazing_carrier_le (T : PilotPlan w P N L C) (i : Fin 6) (hi : 2 ≤ i.val) :
    T.K i ≤ C * (N : ℝ) ^ (9/4 : ℝ) := by
  have hW := (T.limits.2.2 i 0).2.2
  simpa only [frequency, ite_eq_right (Nat.not_lt.mpr hi)] using hW.2.2.1

/-- The grazing window at stage two forces the installed carrier
coefficient to be positive for a positive lattice scale. -/
theorem pilotGrazing_windowConstant_positive (T : PilotPlan w P N L C) (hN : 0 < N) : 0 < C := by
  let i : Fin 6 := 2
  have hi : 2 ≤ i.val := le_rfl
  cases hs : T.sites i 0 with
  | rim f y p => exact (Nat.not_lt.mpr hi (rimWindow_variation_data i 0 hs).1).elim
  | grazing y p u date E =>
    have hK := grazingCarrier_positive hs
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    exact pos_of_mul_pos_left (hK.trans_le (pilotGrazing_carrier_le T i hi))
      (Real.rpow_nonneg hN'.le _)

/-- The joint moments depend only on the indexed bank of TT tensors. A registered
reindexing transfers them to the actual endpoint without changing its physical oscillator,
number cut or coefficient trajectory. -/
theorem grazingTensorMoments_of_selectedReindex (E selected : BumpFrame w)
    (index : Fin E.n ≃ Fin selected.n) (tensor : ∀ j, E.tensor j = selected.tensor (index j))
    {K M R : ℝ} (high : GrazingTensorHigh selected K M)
    (infrared : GrazingTensorInfrared selected K R) :
    GrazingTensorHigh E K M ∧ GrazingTensorInfrared E K R := by
  have reindex (a : Fin E.n → ℝ) :
      grazingTensorFourier E a = grazingTensorFourier selected (a ∘ index.symm) ∧
        grazingSlotNorm a = grazingSlotNorm (a ∘ index.symm) := by
    constructor
    · unfold grazingTensorFourier
      congr 1
      unfold grazingTensorSlice
      exact Fintype.sum_equiv index _ _ fun i => by simp [tensor]
    · unfold grazingSlotNorm
      congr 1
      exact Fintype.sum_equiv index _ _ fun i => by simp
  constructor
  · intro a
    rw [(reindex a).1, (reindex a).2]
    exact high _
  · intro a
    rw [(reindex a).1, (reindex a).2]
    exact infrared _

/-- The joint Fourier moments of the original registered endpoints.
The selected reciprocal frame supplies these moments at its own carrier. -/
def PilotGrazingTensorMoments (T : PilotPlan w P N L C) (M R : ℝ) : Prop :=
  ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
    match T.sites i r.val with
    | .rim _ _ _ => True
    | .grazing _ _ _ _ E =>
      ∀ side, GrazingTensorHigh (E side) (T.K i) M ∧ GrazingTensorInfrared (E side) (T.K i) R

/-- The selected endpoint banks may be located using their tensor indices.
The original plan continues to determine the oscillator and coefficients. -/
theorem pilotGrazingTensorMoments_of_selected {M R : ℝ}
    (registered : ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
        T.sites i r.val = .grazing y p u date E →
        ∀ side, ∃ selected : BumpFrame w, ∃ index : Fin (E side).n ≃ Fin selected.n,
          (∀ j, (E side).tensor j = selected.tensor (index j)) ∧
          GrazingTensorHigh selected (T.K i) M ∧ GrazingTensorInfrared selected (T.K i) R) :
    PilotGrazingTensorMoments T M R := by
  intro i r active
  cases site : T.sites i r.val with
  | rim f y p => trivial
  | grazing y p u date E =>
    intro side
    obtain ⟨selected, index, tensor, high, infrared⟩ := registered i r active site side
    exact grazingTensorMoments_of_selectedReindex (E side) selected index tensor high infrared

/-- The calibrated paired flights on the actual predicted Einstein background
give uniform operator-norm jets on the unchanged endpoint cuts and dates. -/
theorem matchedEinstein_reachedGrazingJets (F : EinsteinFlow c)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∃ Bvalue ≥ 0, ∃ Bvelocity ≥ 0, ∃ B ≥ 1,
      ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
        {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
        {T : PilotPlan w P N L C},
        e.flow = F.flow → e.small ≤ d → e.time ≤ τ → 0 < L →
        ∀ S : History → Tangent, Canonical.Linearizes e S →
        ∀ {ε : ℝ}, Calibrated S T ε → PilotGrazingTensorMoments T M R →
        ∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
        ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
          T.sites i r.val = .grazing y p u date E →
          Nonempty (GrazingCompressionJets (T.arms i r.val) u date E C (T.K i)
            (2 * (Bvalue * B * C) * Real.sqrt C) (2 * (Bvelocity * B * C) * Real.sqrt C)) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, Bvalue, hValue, Bvelocity, hVelocity, B, hB, supply⟩ :=
    matchedEinstein_grazingFrameJets_of_tensorBounds F hM hR
  refine ⟨d, hd, hdF, τ, hτ, hτF, Bvalue, hValue, Bvelocity, hVelocity, B, hB, ?_⟩
  intro x w e H b χ P N L C T hFlow hSmall hTime hL S hLinear ε calibrated moments
    i r authorized y p u date E site
  obtain ⟨_, _, _, rows, _⟩ := calibrated
  have hFlight := (rows i r.val).2.1
  obtain ⟨hReg, hDates⟩ := pilotGrazing_poweredDates site
  have hMoments : ∀ side, GrazingTensorHigh (E side) (T.K i) M ∧
      GrazingTensorInfrared (E side) (T.K i) R := by
    simpa only [site] using moments i r authorized
  exact (supply hFlow hSmall hTime hL S hLinear site hFlight
    hReg P.future.1.le le_rfl le_rfl hDates
    (fun side => (hMoments side).1) (fun side => (hMoments side).2)).2.2

end QG.Scalar.Laboratory.NativePilotAdmission
