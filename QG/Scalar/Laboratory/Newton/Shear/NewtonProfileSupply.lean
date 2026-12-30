import QG.Scalar.Laboratory.Newton.Shear.NewtonProfileOpening
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPositive

/-! Uniformity in the starting label at a fixed nonzero energy.
Both colours use the actual meeting row and the same incident order. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Geometry (xNorm_zero)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- Availability of the two masked expansions near one fixed
positive energy. The ball is chosen before the rate tolerance. -/
def NewtonProfileSupply (c : Constants) (H : Bool → ℕ → ℕ → Op completedHilbert)
    (W : Windows) (rate : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ {z : Amp}, X 2 z → 0 < normAmp z → ∀ {R : ℝ}, 0 < R →
    ∃ ρ > (0:ℝ), ∀ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {x : Amp}, Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
      normAmp (weightAmp (labelWeight 70) x) ≤ R → xNorm 2 (toEnergy c x - z) ≤ ρ →
      ∀ reverse, ∃ y : Amp, NewtonProfileTurns c H W rate C δ L p reverse x y

variable {c : Constants} {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {W : Windows} {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ} {p : ℝ}

/-- Apply the forward case to the actual momentum label. -/
theorem NewtonProfileSupply.momentum (supply : NewtonProfileSupply c H W rate p)
    (hp : 320 ≤ p) : NewtonMomentumProfiles c H W rate := by
  intro a ha hn
  filter_upwards [newton_momentum_small c zero_lt_one hn] with α small
  let z := α • momentumPulse a
  let x := amplitude c.hbar z
  let R := normAmp (weightAmp (labelWeight 70) x) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  obtain ⟨ρ,hρ,steps⟩ := supply (Canonical.CarrierLabels.smoothLabels c z 2) small.2.2.1 hR
  refine ⟨p,hp,?_⟩
  intro δ hδ
  obtain ⟨C,hC,h⟩ := steps δ hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L pair
  have initial : xNorm 2 (toEnergy c x - energyData c z) ≤ ρ := by
    change xNorm 2 (energyData c z - energyData c z) ≤ ρ
    rw [sub_self,xNorm_zero]
    exact hρ.le
  exact pair (amplitude_valid c.quantum z) (fun j => weighted_amplitude_valid j c.quantum z)
    (le_add_of_nonneg_right zero_le_one) initial false

/-- For every target accuracy, one neighbourhood and one tail work
for all starting labels, both orientations and every admissible
incident graph bound. -/
theorem NewtonProfileSupply.pair (supply : NewtonProfileSupply c H W rate p)
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) W first) (hp : 46 ≤ p)
    {z : Amp} (hz : X 2 z) (hpos : 0 < normAmp z)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {x : Amp},
      Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
      normAmp (weightAmp (labelWeight 70) x) ≤ R → xNorm 2 (toEnergy c x - z) ≤ ρ →
      ∀ reverse, ∃ y : Amp, Amplitude y ∧ (∀ m, Amplitude (weightAmp (labelWeight m) y)) ∧
        normAmp (weightAmp (labelWeight 70) y) ≤ 4*R ∧ xNorm 2 (toEnergy c y - z) ≤ ε ∧
        ∀ {A : ℝ}, 0 ≤ A → A * L^(1/64:ℝ) ≤ L^(1/4:ℝ) →
          NewtonColourPair c s visible stage K H near reverse 0 L p A (A * L^(1/64:ℝ)) x y := by
  have target : ∀ w ∈ ({z} : Set Amp), X 2 w ∧ 0 < normAmp w := by
    rintro w (rfl : w = _)
    exact ⟨hz,hpos⟩
  obtain ⟨r,hr,applyPair⟩ := arcs.turns windows target (isCompact_singleton.image_of_continuousOn
    (continuousOn_singleton _ _)) hR
  obtain ⟨δ,hδ,ready⟩ := applyPair (ε/2) (half_pos hε)
  obtain ⟨b,hb,steps⟩ := supply hz hpos hR
  obtain ⟨C,hC,atL⟩ := steps δ hδ
  refine ⟨min b (min r (ε/2)), lt_min hb (lt_min hr (half_pos hε)),?_⟩
  filter_upwards [atL,ready hC] with L get use x hx hw hN hNear reverse
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hNear
  obtain ⟨y,pair⟩ := get hx hw hN h₁ reverse
  obtain ⟨hy,hyW,hX,hY,dist,size,run⟩ :=
    use hp hN ⟨z,rfl,h₂.trans (min_le_left _ _)⟩ pair
  refine ⟨y,hy,hyW,size,?_,fun hA budget => run hA le_rfl budget⟩
  exact (newton_arc_triangle hY hX hz).trans
    ((add_le_add dist (h₂.trans (min_le_right _ _))).trans_eq (add_halves _))

end QG.Scalar.Laboratory
