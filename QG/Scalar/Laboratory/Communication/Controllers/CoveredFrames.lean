import QG.Scalar.Laboratory.Communication.Controllers.FrameBudget
import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightRequest
import QG.Scalar.Laboratory.Communication.Probes.OpenedDates
import QG.Scalar.Laboratory.Communication.Apertures.PacketDifference

/-! Simultaneous enlarged-column estimates on the compact placement
request, including all backward dates of every adjoint product. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ} {U : Canonical.Timing.StockBand A j ε}
  {I : Type} {τ : I → State x.H} {V : Set (Op x.H)} {S : Sectors x.H}

def differencePrice (E : Envelopes) (R L₀ : ℝ) : ℝ≥0∞ :=
  let k := ENNReal.ofReal (50 * L₀^2)
  2 * (2 * ENNReal.ofReal ((R / E.ξ)^2) + k) + k

theorem differencePrice_lt_top (E : Envelopes) (R L₀ : ℝ) : differencePrice E R L₀ < ⊤ := by
  unfold differencePrice
  finiteness

private theorem mass_after_flight (U : Canonical.Timing.StockBand A j ε)
    (u : ℕ → Forty → x.H.E) (a : ℝ) :
    (∑' i, sectionMass (flight U u a i)) = ∑' i, sectionMass (u i) := by
  simp only [sectionMass, flight, QG.Scalar.Laboratory.labLowWait_norm]

theorem afterRow_difference (U : Canonical.Timing.StockBand A j ε)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) {R L₀ : ℝ}
    (hR : confined U.E R)
    (hL : ∀ X Y : Forty, ‖dialAt x j U.d (X+Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖)
    (σ : State x.H) {Q : Op x.H} (hQ : ‖Q‖ ≤ 1)
    {t h : ℝ} (ht : t ∈ Icc (-physicalS j) (4 * physicalS j)) (hh : |h| ≤ 5 * physicalS j) :
    FrameDifference j (afterRow U σ Q t h) (differencePrice U.E R L₀) ∧
      (∑' i, sectionMass (afterRow U σ Q t h i)) ≤ 1 := by
  have ht' : |t - -physicalS j| ≤ 5 * physicalS j := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hF := (packet_frameDifference U.E σ hR).flight U hB ht'
    (packetColumn_mass U.E σ).le hL
  rw [flight_lowColumn] at hF
  have hRow := hF.contract (fun _ => Q) (fun _ => hQ)
  have hm : (∑' i, sectionMass (fun X => Q (Canonical.Timing.lowColumn U σ t i X))) ≤ 1 := by
    refine (ENNReal.tsum_le_tsum fun i => sectionMass_contract
      (v := Canonical.Timing.lowColumn U σ t i) Q hQ).trans ?_
    rw [← flight_lowColumn, mass_after_flight, packetColumn_mass]
  refine ⟨hRow.flight U hB hh hm hL, ?_⟩
  rw [afterRow, mass_after_flight]
  exact hm

def CoveredFrames (U : Canonical.Timing.StockBand A j ε) (N : ℕ)
    (τ : I → State x.H) (V : Set (Op x.H)) : Prop :=
  ∀ k, ∀ Q ∈ returns V, ∀ t ∈ Icc (-physicalS j) (4*physicalS j),
    ∀ h : ℝ, |h| ≤ 5*physicalS j →
      FrameEstimate U.labels U.P (afterRow U (τ k) Q t h) (rapidCost j N)

/-- All sharp exits are paid on this same request. The graph order is
chosen before the stage and the estimate is uniform in its column indices. -/
theorem eventually_coveredFrames [Finite I] (w : Field x)
    (hF : x.F = S.fock c.hbar) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {ι : Type} {A : OscFrame w ι} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε),
      U.B = QG.Scalar.Laboratory.LabTriangle.triangle → ∀ {R L₀ : ℝ}, confined U.E R →
      (∀ X Y : Forty, ‖dialAt x j U.d (X+Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖) →
      differencePrice U.E R L₀ ≤ ENNReal.ofReal j →
      ∀ {τ : I → State x.H} {V : Set (Op x.H)} {hj : 2 ≤ j}
        {hs : IsSelfAdjoint U.d} {hd : ‖U.d‖ ≤ physicalS j} {hV : IsCompact V},
        (∀ Q ∈ V, ‖Q‖ ≤ 1) →
        (flightRequest U.labels hj U.E U.d hs hd τ hV).Covers U.P →
        (∀ k, ∀ Q ∈ returns V, ∀ t ∈ Icc (-physicalS j) (4*physicalS j),
          ∀ h : ℝ, |h| ≤ 5*physicalS j →
            UnitGraph S j (N+1) (afterRow U (τ k) Q t h) (ENNReal.ofReal j)) →
        CoveredFrames U N τ V := by
  filter_upwards [eventually_frame_exit hF N] with j hExit
  intro ι A ε U hB R L₀ hR hL hPrice τ V hj hs hd hV hNorm hCover hGraph k Q hQ t ht h hh
  obtain ⟨hDiff, hMass⟩ := afterRow_difference U hB hR hL (τ k) (returns_norm hNorm Q hQ) ht hh
  exact ⟨hDiff.finite, hMass,
    hExit U.labels hPrice le_rfl hDiff (hGraph k Q hQ t ht h hh),
    flightRequest_miss hB hCover k hQ ht hh⟩

variable {q D : ℕ} {r t stop : ℝ} {ρ : State x.H} {β : Type}

theorem CoveredFrames.before (h : CoveredFrames U (comparisonOrder q (D+1)+3) τ V)
    (hRule : FlightRule U S q D r) (k : I) (ht : t ≤ 4*physicalS j)
    (hIn : Departure U S q D r (-physicalS j) ρ.vec
      (fun i X => packet U.E j X • (τ k).vec i)) :
    Canonical.Timing.before U q t ρ (τ k) := by
  apply FlightRule.before hRule ht hIn
  intro a ha
  rw [← afterRow_one]
  exact h k 1 (mem_insert _ _) a ⟨ha.1, ha.2.trans ht⟩ 0 (by rw [abs_zero]; unfold physicalS; positivity)

/-- Beyond the common preplacement tests, the two true starting prices
are needed only at the opening, on the single row and the adjoint product. -/
def RowDeparture (U : Canonical.Timing.StockBand A j ε) (S : Sectors x.H) (q D : ℕ) (r t : ℝ)
    (ρ σ : State x.H) (W Q : Op x.H) : Prop :=
  Departure U S q D r t (fun i => W (bareColumn ρ j t i))
    (fun i X => Q (Canonical.Timing.lowColumn U σ t i X))

private theorem CoveredFrames.row (h : CoveredFrames U (comparisonOrder q (D+1)+3) τ V)
    (k : I) {W Q : Op x.H} (hQ : Q ∈ returns V) (ht : t ∈ Icc (-physicalS j) (4*physicalS j))
    (he : stop ∈ Icc (-physicalS j) (4*physicalS j)) (hIn : RowDeparture U S q D r t ρ (τ k) W Q) :
    RowEstimates U S q D r t stop ρ (τ k) W Q := by
  refine ⟨hIn, fun b hb => h k Q hQ t ht _ ?_⟩
  have ha : b ∈ Icc (-physicalS j) (4*physicalS j) :=
    Icc_subset_Icc (le_min ht.1 he.1) (max_le ht.2 he.2) hb
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, ht.1, ht.2]

theorem CoveredFrames.offer (h : CoveredFrames U (comparisonOrder q (D+1)+3) τ V)
    (k : I) {W Q : β → Option β → Op x.H} (hQ : ∀ l f, Q l f ∈ V)
    (ht : t ∈ Icc (-physicalS j) (4*physicalS j)) (he : stop ∈ Icc (-physicalS j) (4*physicalS j))
    (hIn : ∀ l f, RowDeparture U S q D r t ρ (τ k) (W l f) (Q l f) ∧
      ∀ l' f', RowDeparture U S q D r t ρ (τ k)
        ((W l' f').adjoint * W l f) ((Q l' f').adjoint * Q l f)) :
    OfferEstimates U S q D r t stop ρ (τ k) W Q := by
  have hStart : -physicalS j ∈ Icc (-physicalS j) (4*physicalS j) := left_mem_Icc.mpr (ht.1.trans ht.2)
  intro l f
  refine ⟨CoveredFrames.row h k (.inr (.inl (hQ l f))) ht he (hIn l f).1, fun l' f' => ?_⟩
  exact CoveredFrames.row h k
    (.inr (.inr ⟨(Q l' f', Q l f), ⟨hQ l' f', hQ l f⟩, rfl⟩)) ht hStart ((hIn l f).2 l' f')

end QG.Scalar.Measurements.Laboratory
