import QG.Scalar.Laboratory.Controls.PhysicalScoreInputs
import QG.Scalar.Laboratory.Controls.Calendar
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstWaitCharge

/-! The physical score has an Einstein development on the first laboratory wait. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Lab QG.Canonical

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.AuxiliaryPrice

/-- Every admissible reading of the actual aperture has a lifted carrier
score with its original stationary entrance and full first development.
The auxiliary and ADM bounds are uniform over readings and phases. The
first wait is chosen before the later reading, whose difference yields the
original restart input at any nonnegative tolerance. -/
theorem eventually_apertureFirstWait {c : Constants} {x : Realized c} {w : Field x}
    {d n q steps : ℕ → ℕ} {ξ : ℕ → ℝ} (A : ∀ j, Aperture w j (d j))
    (hm : ∀ᶠ j in atTop, pricedMesh (A j) (n j) (q j) (steps j) (ξ j))
    (hq : Tendsto q atTop atTop) {price η δ : ℝ} (hprice : 0 < price)
    (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B ≥ 0, ∃ K ≥ 0, ∀ᶠ j : ℕ in atTop,
      let S := physicalS j
      let Q := S * carrier j
      ∀ z : Readings (d j), radiusSq z ≤ (A j).R ^ 2 →
        ∃ u, liftScores (A j) z false u ∧ CarrierInput S Q price u ∧
          ∃ (a : ℝ → Aux) (E : CarrierEntranceSlice c Q u a) (Z : ℝ → Development),
            QG.Canonical.solvesCarrier c Q u a Z ∧ auxPrice Q 12 a (B * weakScale S ^ 2) ∧
            CarrierEntranceGraph Q S B a ∧ S ^ (-1 + δ) < 1 ∧
            (∀ θ, QG.Canonical.Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B (S ^ (-1 + δ)) ∧
              developsFrom (Z θ) (-1) c (E.amplitude θ) (a θ) ∧
              (∀ y, CarrierCauchyJetEq (Z θ) (E.development θ) (-1,y) (-1,y)) ∧
              ∃ p : Four, QG.Canonical.Lab.EndCharge c (Z θ) (-1) p ∧
                ‖p‖ ≤ K * weakScale S ^ 2) ∧
            ∀ y : Readings (d j), radiusSq y ≤ (A j).R ^ 2 →
              ∀ ε ≥ (0 : ℝ), ∃ v, liftScores (A j) (y - z) true v ∧ RestartInput S ε v := by
  obtain ⟨B, hB, K, hK, hWait⟩ :=
    eventually_exists_carrierFirstWait_withCharge c hprice.le hη hηδ hδ
  have hScale : Tendsto physicalS atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨B, hB, K, hK, ?_⟩
  filter_upwards [hScale.eventually hWait, eventually_carrierSlope,
    eventually_apertureCarrierInput A hm hq hprice, eventually_apertureRestartInput A hm hq]
    with j hWait hCarrier hScore hRestart
  intro S Q z hz
  obtain ⟨u, hu, hInput⟩ := hScore z hz
  obtain ⟨a, E, Z, hSolve, hAux, hGraph, hSmall, hSlab⟩ := hWait Q hCarrier.1 hCarrier.2 u hInput
  exact ⟨u, hu, hInput, a, E, Z, hSolve, hAux, hGraph, hSmall, hSlab,
    fun y hy ε hε => hRestart y z hy hz ε hε⟩

/-- The entire allowed opening windows of both timetables lie in the
unscaled first wait. Every opening is strictly after its entrance at
`-1`, and leaves a full time unit before `4`. -/
theorem aperture_openingDates {S : ℝ} {n : ℕ} (hS : 0 < S) (hn : 4 ≤ n) :
    (∀ s t, |t - offer s S n| ≤ 0.01 * cell S n → t / S ∈ Ioc (-1 : ℝ) 3) ∧
    (∀ (z : Timing.Check) direct t, |t - z.whenOffered S n direct| ≤ 0.01 * cell S n →
      t / S ∈ Ioc (-1 : ℝ) 3) := by
  have hd : 0 < cell S n := by
    unfold cell link
    have hn₀ : 0 < n := by omega
    positivity
  have hDate {t : ℝ} (h : cell S n ≤ t + S ∧ t ≤ 3*S) : t / S ∈ Ioc (-1 : ℝ) 3 := by
    refine ⟨(lt_div_iff₀ hS).mpr ?_, (div_le_iff₀ hS).mpr h.2⟩
    linarith [h.1]
  exact ⟨fun s _ ht => hDate (main_opening_clockBounds s hS hn ht),
    fun z direct _ ht => hDate (calibration_opening_clockBounds z direct hS hn ht)⟩

end QG.Scalar.Laboratory
