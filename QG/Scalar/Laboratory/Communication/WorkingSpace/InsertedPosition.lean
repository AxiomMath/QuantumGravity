import QG.Scalar.Laboratory.Communication.WorkingSpace.InsertedFlight
import QG.Scalar.Laboratory.Communication.Offers.PositionBudget
import QG.Scalar.Laboratory.Communication.Controllers.Preplacement

/-! A single width ceiling and cofinal tail for all placed stocks
with a fixed bound on the spatial variation of the dial. -/

noncomputable section

open Filter Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing
open QG.Scalar.Laboratory.LabTriangle.PositionPacket (momentBound)

set_option autoImplicit false

/-- The width and stage are fixed from the Lipschitz constant and error budget. -/
theorem eventually_insertedCentre_of_lipschitz {k : ℕ} (L₀ : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ ξ₀ > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ (b : Budget k), b.width ≤ ξ₀ →
      ∀ {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}
        {ε : ℝ} (U : Canonical.Timing.StockBand A j ε),
        U.E = b.packet → U.B = QG.Scalar.Laboratory.LabTriangle.triangle →
        (∀ X Y : Forty, ‖dialAt x j U.d (X + Y) - dialAt x j U.d X‖ ≤ L₀ * ‖Y‖) →
        ∀ {q : ℕ}, 1 ≤ q →
          ∀ {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}, BandReader x S j T →
            ∀ (τ : State x.H) (Q : Op x.H), ‖Q‖ ≤ 1 →
              ∀ {a t h : ℝ}, t ∈ Icc (-physicalS j) (4 * physicalS j) →
                |h| ≤ 5 * physicalS j →
                ∀ {v : ℕ → x.H.E},
                  FrameEstimate U.labels U.P (afterRow U τ Q t h) (rapidCost j 1) →
                  costThrough U q a v (afterRow U τ Q t h) →
                  centreColumnError v (fun i => cis (-baseMass j * (a + physicalS j)) •
                    x.J (insertPacket T U.E j (lowWait U centres h (Q (lowWait U centres
                      (t + physicalS j) (τ.vec i)))))) ≤ ENNReal.ofReal B := by
  let moment := momentBound (QG.Scalar.Laboratory.packetEnvelopes 1 zero_lt_one) 2
  let price := 200 * L₀ ^ 2 * moment
  have hMax : 0 < max 1 price := zero_lt_one.trans_le (le_max_left _ _)
  have hQuarter : 0 < B / 4 := by positivity
  refine ⟨min 1 ((B / 4) / max 1 price), lt_min zero_lt_one (div_pos hQuarter hMax), ?_⟩
  filter_upwards [eventually_physicalLift_cost hQuarter] with j hj
  intro b hb c x w ι A ε U hPacket hTriangle hL q hq S T hT τ Q hQ a t h ht hh v hf hc
  have hOne := hb.trans (min_le_left _ _)
  have hSq : b.width ^ 2 ≤ b.width := by
    nlinarith only [mul_nonneg b.pos.le (sub_nonneg.mpr hOne)]
  have hPosition : 200 * L₀ ^ 2 * U.E.ξ ^ 2 * momentBound U.E 2 ≤ B / 4 := calc
    _ = price * b.width ^ 2 := by
      rw [hPacket]
      change 200 * L₀ ^ 2 * b.width ^ 2 * moment = price * b.width ^ 2
      unfold price
      ring
    _ ≤ max 1 price * b.width ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    _ ≤ max 1 price * b.width := mul_le_mul_of_nonneg_left hSq hMax.le
    _ ≤ B / 4 := by
      rw [mul_comm]
      exact (le_div_iff₀ hMax).mp (hb.trans (min_le_right _ _))
  refine (hT.costThrough_insertPacket hTriangle ht hh hL Q hQ τ hf hc).trans
    ((mul_le_mul' le_rfl (add_le_add (hj hq) (ENNReal.ofReal_le_ofReal hPosition))).trans_eq ?_)
  rw [← ENNReal.ofReal_add hQuarter.le hQuarter.le, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m r k : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

theorem UnitController.eventually_insertedCentre
    (K : UnitController E₀ install₀ F₀ P R η r) {B : ℝ} (hB : 0 < B) :
    ∃ ξ₀ > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ (b : Budget k), b.width ≤ ξ₀ →
      ∀ {w : Field x} {ι : Type} {A : OscFrame w ι} (U : Canonical.Timing.StockBand A j ε),
        U.E = b.packet → U.B = QG.Scalar.Laboratory.LabTriangle.triangle →
        U.d = carry (E₀.B.scaling (physicalS j)) K.d →
        ∀ {q : ℕ}, 1 ≤ q →
          ∀ {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}, BandReader x S j T →
            ∀ (τ : State x.H) (Q : Op x.H), ‖Q‖ ≤ 1 →
              ∀ {a t h : ℝ}, t ∈ Icc (-physicalS j) (4 * physicalS j) →
                |h| ≤ 5 * physicalS j →
                ∀ {v : ℕ → x.H.E},
                  FrameEstimate U.labels U.P (afterRow U τ Q t h) (rapidCost j 1) →
                  costThrough U q a v (afterRow U τ Q t h) →
                  centreColumnError v (fun i => cis (-baseMass j * (a + physicalS j)) •
                    x.J (insertPacket T U.E j (lowWait U centres h (Q (lowWait U centres
                      (t + physicalS j) (τ.vec i)))))) ≤ ENNReal.ofReal B := by
  obtain ⟨L₀, _, hLip⟩ := uniform_dialAt_lipschitz (PresetScale.unit_fock E₀) K.conjugate
  obtain ⟨ξ₀, hξ₀, hInsert⟩ := eventually_insertedCentre_of_lipschitz (k := k) L₀ hB
  refine ⟨ξ₀, hξ₀, ?_⟩
  filter_upwards [hInsert] with j hj
  intro b hb w ι A U hPacket hTriangle hDrive
  refine hj b hb U hPacket hTriangle ?_
  intro X Y
  rw [hDrive]
  exact hLip j X Y

end QG.Scalar.Measurements.Laboratory
