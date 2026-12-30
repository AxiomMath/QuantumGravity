import QG.Scalar.Laboratory.Communication.Offers.DatedColumns
import QG.Scalar.Laboratory.Communication.Offers.DatedResidual
import QG.Scalar.Laboratory.Communication.Offers.DatedWriter
import QG.Scalar.Laboratory.Communication.Offers.HeldPrivacy
import QG.Scalar.Laboratory.Communication.Offers.LinkReadout
import QG.Scalar.Laboratory.Communication.Offers.PilotVacancy
import QG.Scalar.Laboratory.Communication.Offers.PilotWriter

/-! The dated branches give the physical station columns on a long relay. -/

noncomputable section
open Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness
open private occupationVacancyProjection_exists from QG.Scalar.Laboratory.Communication.Offers.PilotVacancy
open private pilot_gate_local_sum from QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory
open private rail_not_pilot from QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
open private main_long_origin from QG.Scalar.Laboratory.Communication.Offers.PressedLanding
open private trialFlag_sub_normSq from QG.Scalar.Laboratory.Communication.Offers.TrialChecked

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {A : OscFrame w (StageIndex n)}

private theorem station_not_pilot (r : ℕ) {i : StageIndex n}
    (hi : i ∈ range (Function.uncurry (StageLayout.station r))) : i ∉ StageLayout.pilotModes n := by
  obtain ⟨⟨b, k⟩, rfl⟩ := hi
  exact rail_not_pilot _ b k

private theorem stationVacancy_datedPilot (D : Ordinary A) {J : Unitary x.H x.H}
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (r : ℕ) (y : Means (StageIndex n)) (τ : ℝ)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i τ = 0)
    {Q : Op x.H} (hQ : A.check {b | ∀ t k, b (StageLayout.station r t k) = 0} Q) :
    ∀ u, (∀ i ∈ range (Function.uncurry (StageLayout.station r)),
      u ∈ zeroOccupation D.toColumns i) →
      Q (J (x.F.D (datedPilotLabel A y τ) u)) = J (x.F.D (datedPilotLabel A y τ) u) := by
  let I := StageLayout.station (n := n) r
  let V := x.F.D (datedPilotLabel A y τ)
  let vacant (b : StageIndex n → ℕ) := ∀ i ∈ range (Function.uncurry I), b i = 0
  obtain ⟨P, _, hP, hFix⟩ := occupationVacancyProjection_exists D.toColumns (range (Function.uncurry I))
  have hVacant (b : StageIndex n → ℕ) : vacant b ↔ ∀ t k, b (I t k) = 0 := by
    constructor
    · exact fun h t k => h _ ⟨(t, k), rfl⟩
    · rintro h _ ⟨⟨t, k⟩, rfl⟩
      exact h t k
  obtain ⟨U, hU⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  have hGauge : Q.comp (unitaryOp J) = (unitaryOp J).comp P := by
    apply onTotal (QG.Scalar.Laboratory.labColumnTotal D.toColumns)
    rintro ⟨b, u⟩
    change Q (J (D.V b u)) = J (P (D.V b u))
    rw [hU, hQ, hP]
    by_cases hb : vacant b
    · have h : b ∈ {b | ∀ t k, b (I t k) = 0} := (hVacant b).mp hb
      rw [ite_eq_left h, ite_eq_left hb, hU]
    · have h : b ∉ {b | ∀ t k, b (I t k) = 0} := fun h => hb ((hVacant b).mpr h)
      rw [ite_eq_right h, ite_eq_right hb, map_zero]
  have hComm : Commute P (unitaryOp V) := by
    rw [show V = pilotShiftAt A (StageLayout.pilotModes n) y τ from
      (pilotShiftAt_eq_dated A _ y τ hOff).symm]
    refine pilot_gate_local_sum D J hJ _ y τ P (fun (_ : Unit) b => b)
      (fun _ b => if vacant b then 1 else 0) ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ he => he) ?_
    · intro b u
      rw [hP]
      by_cases hb : vacant b
      · rw [ite_eq_left hb]
        simp [hb]
      · rw [ite_eq_right hb]
        simp [hb]
    · intro _ b d he
      have he' : vacant b ↔ vacant d := by
        unfold vacant
        exact forall_congr' fun i => forall_congr' fun hi => by
          rw [he i (station_not_pilot r hi)]
      simp only [he']
  intro u hu
  have h := DFunLike.congr_fun hGauge (V u)
  have hV := DFunLike.congr_fun hComm.eq u
  change Q (J (V u)) = J (P (V u)) at h
  change P (V u) = V (P u) at hV
  rw [h, hV, hFix u hu]

namespace Equipment

variable (E : Equipment w (physicalS j) n) (install : Program → State x.H) {s : Program}

local notation "S" => physicalS j
local notation "App" => E.apparatus install
local notation "Y" => PresetTable.means E install (Sum.inl s)

/-- The two dated flag bounds imply the original station comparison on
every time in the corresponding long relay interval. -/
theorem relayColumns_of_datedBranches {t a δ : ℝ} {r : ℕ}
    (C : Canonical.Timing.Circle E.D S δ Y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hUse : uses C (StageParity.drive E.D S)) {G : ℝ → Unitary x.H x.H}
    (hG : GateDerivative C G) {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
    (hDiv : 4 ∣ n) (hδ : 0 ≤ δ) (hLong : s.trial = .long) (hAccept : s.accept = true)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n) (hr : r ∈ Finset.range (n + 1))
    (ha : a ∈ relayLinkInterval s S n t r)
    (hBranches : DatedBranches E.D j Y J G (install s) t a δ s.accept
      (E.compared install s t).write (branch (E.opening install s t))) :
    ∃ σ, E.StationColumnComparison install s t a δ r σ := by
  obtain ⟨blank, hBlank, hError⟩ := hBranches
  let o := E.opening install s t
  let I := (App).station r
  let V := x.F.D (datedPilotLabel E.modes Y (a / S))
  let G' := gateFromDate G (t / S)
  let σ := inFrame (((G' (a / S)).trans V).trans J) blank
  let W := QG.Scalar.Laboratory.labPressedWriter (App).modes.toColumns I (E.station_live install r)
  have hRelay := gatePart_pressed_link C hLong E.hS E.hn hDiv hUse ht
    (gateDerivative_fromDate hG (t / S)) (gateFromDate_at G (t / S)) hr ha
  have hOff (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) : Y i (a / S) = 0 :=
    congrFun (PresetTable.means_eq_zero_off_pilots E install (.inl s) hi) _
  obtain ⟨Q, hQ⟩ := QG.Scalar.Laboratory.labOccupationCheck_exists (App).modes {b | ∀ t k, b (I t k) = 0}
  have hFix := stationVacancy_datedPilot E.D hJ r Y (a / S) hOff hQ
  have hVac (m : ℕ) : Q (σ.vec m) = σ.vec m := by
    obtain ⟨v, hv⟩ := hBlank m
    change Q (J (V (G' (a / S) (blank.vec m)))) = J (V (G' (a / S) (blank.vec m)))
    rw [← hv]
    exact hFix _ (hRelay v (0, 0)).1
  have hGauge (l : Lab.Letter) (u : x.H.E) :
      J (relayPressedWriter E.D r l u) = W l (J u) := by
    have h := QG.Scalar.Laboratory.labWorkingGauge_writer hJ I W (QG.Scalar.Laboratory.labPressedWriter E.D.toColumns I (E.station_live install r))
      (fun i b v => QG.Scalar.Laboratory.labPressedWriter_apply E.modes.toColumns I (E.station_live install r) i b v)
      (fun i b v => QG.Scalar.Laboratory.labPressedWriter_apply E.D.toColumns I (E.station_live install r) i b v) l
    have hAt := DFunLike.congr_fun h (J u)
    rw [carryAt] at hAt
    exact hAt
  have hWriter (l : Lab.Letter) (u : x.H.E) :
      V (relayPressedWriter E.D r l u) = relayPressedWriter E.D r l (V u) := by
    have h := labPressedWriter_commute_datedPilot E.D J hJ Y (a / S) hOff I
      (E.station_live install r) (fun i hi h => station_not_pilot r h hi) l
    exact DFunLike.congr_fun h.eq.symm u
  have hIdeal (l : Lab.Letter) (accept : Bool) (m : ℕ) :
      J (V (trialColumnAt G S t a (idealPilotRow s.accept ((E.compared install s t).write l) l
        (blank.vec m) (if accept then none else some l)))) =
      if accept = s.accept then W (if accept then l else (0, 0)) (σ.vec m) else 0 := by
    cases accept
    · simp [hAccept, idealPilotRow, trialColumnAt]
    · simp only [hAccept, ite_true, idealPilotRow]
      obtain ⟨v, hv⟩ := hBlank m
      change J (V (G' (a / S) ((E.compared install s t).write l (blank.vec m)))) =
        W l (J (V (G' (a / S) (blank.vec m))))
      have hOrigin : (E.opening install s t).input = StageLayout.station 0 := main_long_origin hLong
      rw [← hv, (E.compared install s t).doubles, hOrigin]
      rw [← QG.Scalar.Laboratory.labPressedWriter_apply E.D.toColumns (StageLayout.station 0) (StageLayout.station_live 0)]
      change J (V (G' (a / S) (relayPressedWriter E.D 0 l (E.D.V 0 v)))) = _
      rw [(hRelay v l).2, hWriter, hGauge]
  have hResidual := mainDatedResidual_sqrt_le_of_centreColumnError (n := n) o s W σ (a - t) hδ (by
    intro l accept
    dsimp only
    have h := hError l accept
    dsimp only at h
    rw [funext (hIdeal l accept)] at h
    simpa only [V, o, mul_comm (a - t) c.length, E.stock_columns install rfl s t] using h)
  obtain ⟨U, hU⟩ := QG.Scalar.Laboratory.labFlagWait_exists o.split (x.wait ((a - t) * c.length))
  refine ⟨σ, Q, U, hQ, hVac, hU, ?_⟩
  convert hResidual using 3
  unfold mainDatedResidual
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun m => ?_
  simp only [hAccept, ite_true]
  change ‖U (o.supply.enter l (o.supply.stock.vec m)) - o.split.pair (W l (σ.vec m)) (ket none)‖ ^ 2 = _
  rw [o.branches, map_add, hU, hU]
  have hz : o.split.pair 0 (ket (some l)) = 0 := (pairWith o.split (ket (some l))).map_zero
  rw [← add_zero (o.split.pair (W l (σ.vec m)) (ket none)), ← hz, trialFlag_sub_normSq, sub_zero]

end Equipment
end QG.Scalar.Measurements.Laboratory
