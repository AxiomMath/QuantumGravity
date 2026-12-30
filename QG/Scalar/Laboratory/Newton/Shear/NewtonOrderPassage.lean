import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRepresentative
import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderProfiles
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedTurns

/-! Entry and exit label bounds for the two rotations around the middle flight. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors b widths C)

/-- A middle passage with separate entry and exit label orders. The
exit bound precedes the requested accuracy of the reverse pair. -/
def NewtonMixedPassage (p : ℝ) (nIn nOut : ℕ) (z : Label) (target : Amp) (t : ℝ) (Q : Set Amp) : Prop :=
  ∀ D > (0:ℝ), ∀ ρ > (0:ℝ), ∀ R > (0:ℝ), ∃ B > (0:ℝ),
  ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ L : ℝ in atTop,
  ∀ {x : Amp}, Amplitude x → (∀ j, Amplitude (weightAmp (labelWeight j) x)) →
    normAmp (weightAmp (labelWeight nIn) x) ≤ R →
    xNorm 2 (toEnergy c x - newtonStrongCentre c (energyData c z)) ≤ r →
    ∃ (f : ℝ → Amp) (M : ℝ), f 0 = x ∧ normAmp (weightAmp (labelWeight nOut) (f t)) ≤ B ∧
      xNorm 2 (toEnergy c (f t) - newtonStrongCentre c target) ≤ ε ∧
      0 ≤ M ∧ Real.exp (|t| * M + 1) ≤ L^(1/64:ℝ) ∧
      let J := (1+L^(1/(16*p)))^p * Real.exp (|t| * M + 1)
      NewtonSignedPath S.design trial.stages completedSectors Q D ρ L t p M J f

/-- A middle passage with the same label order at entry and exit. -/
def NewtonOrderPassage (p : ℝ) (n : ℕ) (z : Label) (target : Amp) (t : ℝ) (Q : Set Amp) : Prop :=
  NewtonMixedPassage S trial p n n z target t Q

/-- Use the entry order for the first pair and the exit order for the last pair.
The first pair fixes the incident bound for the middle motion, whose
output in turn fixes the bound for the last pair. -/
theorem newton_mixed_passage {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first nIn nOut : ℕ}
    {p t : ℝ} {z : Label} {target : Amp} {Q : Set Amp}
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (supplyIn : NewtonOrderProfiles c H S.design.windows rate p nIn)
    (supplyOut : NewtonOrderProfiles c H S.design.windows rate p nOut)
    (hp : 46 ≤ p) (hnIn : 70 ≤ nIn) (hnOut : 70 ≤ nOut) (hz : 0 < normAmp (energyData c z))
    (ht : X 67 target) (hpos : 0 < normAmp target)
    (path : NewtonMixedPassage S trial p nIn nOut z target t Q) :
    NewtonSignedTurns S trial s visible stage K H near z target t Q := by
  have hEntry := newton_shear_positive c (Canonical.CarrierLabels.smoothLabels c z 2) hz
  have hExit := newton_shear_positive c (Geometry.lower_X (by decide : 2 ≤ 67) ht).1 hpos
  obtain ⟨R,hR,start⟩ := newton_order_entry (lateShear c) z nIn
  have hp' : 17 ≤ p := by linarith only [hp]
  intro D hD ρ hρ η hη
  obtain ⟨B,hB,solve⟩ := path D hD ρ hρ (R+2) (by positivity)
  obtain ⟨T,hT,finish⟩ := newton_shear_finish (lateShear c) ht
    (show 0 ≤ B+2 by positivity)
  obtain ⟨ε,hε,undo⟩ := finish η hη
  obtain ⟨δ,hδ,back⟩ := supplyOut.pair arcs windows hp hnOut hExit.1 hExit.2 hB hε
  obtain ⟨r,hr,middle⟩ := solve δ hδ
  obtain ⟨κ,hκ,forth⟩ := supplyIn.pair arcs windows hp hnIn hEntry.1 hEntry.2 hR hr
  refine ⟨p,hp',T,hT,?_⟩
  filter_upwards [start κ hκ,forth,middle,back,undo,newton_turn_prices hp' one_pos]
    with L entry forward evolve reverse recover prices hL
  have hA : 0 < L^(1/64:ℝ) := Real.rpow_pos_of_pos hL _
  obtain ⟨hx,hw,hSize,hNear⟩ := entry hL
  obtain ⟨x,hx',hw',hSize',hNear',firstPair⟩ := forward hx hw hSize hNear false
  obtain ⟨f,M,h0,hExitSize,hExitNear,hM,hTime,hPath⟩ := evolve hx' hw' hSize' hNear'
  obtain ⟨y,hy,hyW,hyB,hyε,lastPair⟩ := reverse (hPath.1 t)
    (hPath.2.2 t right_mem_uIcc).1 hExitSize hExitNear true
  have h70 := (newton_lower_label hnOut hy (hyW nOut)).2.trans hyB
  obtain ⟨Y,hY,hAmp,accurate,high,size,eq⟩ := recover hL hy hyW h70 hyε
  have budget := prices hA (Real.exp_pos _) hA le_rfl hTime le_rfl
  refine ⟨f,Y,M,hY,hAmp,accurate,high,size,hM,hTime,?_,hPath,?_⟩
  · rw [h0]
    exact firstPair (by positivity) budget.1
  · exact (lastPair (by positivity) budget.2.2.2).terminal_ae eq

/-- Specialize the two column estimates to the same label order. -/
theorem newton_order_passage {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first n : ℕ}
    {p t : ℝ} {z : Label} {target : Amp} {Q : Set Amp}
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (supply : NewtonOrderProfiles c H S.design.windows rate p n)
    (hp : 46 ≤ p) (hn : 70 ≤ n) (hz : 0 < normAmp (energyData c z))
    (ht : X 67 target) (hpos : 0 < normAmp target)
    (path : NewtonOrderPassage S trial p n z target t Q) :
    NewtonSignedTurns S trial s visible stage K H near z target t Q :=
  newton_mixed_passage S trial arcs windows supply supply hp hn hn hz ht hpos path

end QG.Scalar.Laboratory
