import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderPassage

/-! Both endpoints for all the calibrated trials. The middle
passages use the field of the chosen slab and its one fit. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

/-- The entry and exit supplies apply to all four differences, both
reference pulses and the tensor launch at the same joint order and rate. -/
theorem newton_mixed_trials {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first nIn nOut : ℕ} {p : ℝ}
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (supplyIn : NewtonOrderProfiles c H S.design.windows rate p nIn)
    (supplyOut : NewtonOrderProfiles c H S.design.windows rate p nOut)
    (hp : 46 ≤ p) (hnIn : 70 ≤ nIn) (hnOut : 70 ≤ nOut)
    {F : Chart c} (e : Canonical.Evolution F) (T : History → Tangent) (δ : ℝ)
    (paths : NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonMixedPassage S trial p nIn nOut z (e.flow (energyData c z) t) t (newtonTrialCentres e z t))) :
    NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonSignedTurns S trial s visible stage K H near z (e.flow (energyData c z) t) t
        (newtonTrialCentres e z t)) := by
  intro a q g E hCal
  filter_upwards [newton_hit_positive e T δ a q g E hCal,paths a q g E hCal]
    with y positive motion hα ht z h hz he hnz
  obtain ⟨hs,smooth,hf⟩ := positive hα ht z h hz he
  exact newton_mixed_passage S trial arcs windows supplyIn supplyOut hp hnIn hnOut hs (smooth 67) hf
    (motion hα ht z h hz he hnz)

/-- Specialize the seven trial passages to a common entry and exit order. -/
theorem newton_order_trials {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)
    {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first n : ℕ} {p : ℝ}
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (supply : NewtonOrderProfiles c H S.design.windows rate p n)
    (hp : 46 ≤ p) (hn : 70 ≤ n)
    {F : Chart c} (e : Canonical.Evolution F) (T : History → Tangent) (δ : ℝ)
    (paths : NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonOrderPassage S trial p n z (e.flow (energyData c z) t) t (newtonTrialCentres e z t))) :
    NewtonTrialFits e T δ (fun z _ t => z ≠ 0 →
      NewtonSignedTurns S trial s visible stage K H near z (e.flow (energyData c z) t) t
        (newtonTrialCentres e z t)) :=
  newton_mixed_trials S trial arcs windows supply supply hp hn hn e T δ paths

end QG.Scalar.Laboratory
