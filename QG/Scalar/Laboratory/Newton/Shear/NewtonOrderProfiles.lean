import QG.Scalar.Laboratory.Newton.Shear.NewtonProfileSupply

/-! Carry the label order used by both Stone products across a pair of
turns. The physical position tests need only the lower order 70. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The initial bound is at the order required by the physical column.
The two unit steps may each spend one unit of that bound. -/
def NewtonOrderProfiles (c : Constants) (H : Bool → ℕ → ℕ → Op completedHilbert)
    (W : Windows) (rate : ℕ → ℝ) (p : ℝ) (n : ℕ) : Prop :=
  ∀ {z : Amp}, X 2 z → 0 < normAmp z → ∀ {R : ℝ}, 0 < R →
    ∃ ρ > (0:ℝ), ∀ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop,
    ∀ {x : Amp}, Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
      normAmp (weightAmp (labelWeight n) x) ≤ R → xNorm 2 (toEnergy c x - z) ≤ ρ →
      ∀ reverse, ∃ y : Amp, NewtonProfileTurns c H W rate C δ L p reverse x y ∧
        normAmp (weightAmp (labelWeight n) y) ≤ R+2

/-- At every fixed order the actual large kick has a single bound
before any choice of the entrance tolerance. -/
theorem newton_order_entry {c : Constants} (A : Shear c) (z : Label) (n : ℕ) :
    ∃ R > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let f := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
      Amplitude f ∧ (∀ j, Amplitude (weightAmp (labelWeight j) f)) ∧
      normAmp (weightAmp (labelWeight n) f) ≤ R ∧
      xNorm 2 (toEnergy c f - newtonStrongCentre c (energyData c z)) ≤ ε := by
  obtain ⟨_,_,entry⟩ := newton_shear_start A z
  obtain ⟨K,hK,price⟩ := newtonFittedCenter_weighted A n
  let g := amplitude c.hbar z
  let R := normAmp (weightAmp (labelWeight n) g) +
    K * normAmp (weightAmp (labelWeight (n+2)) g)^2
  have hR : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hK (sq_nonneg _))
  refine ⟨R+1,by positivity,?_⟩
  intro ε hε
  filter_upwards [entry ε hε] with L start hL f
  obtain ⟨hf,hw,_,_,close⟩ := start hL
  have hG (j : ℕ) := weighted_amplitude_valid j c.quantum z
  exact ⟨hf,hw,(price hL (amplitude_valid c.quantum z) (hG n) (hG (n+2))).2.trans
    (le_add_of_nonneg_right zero_le_one),close⟩

/-- The same two colour solutions supply the masked word, the amplified
incident graph and the high-order entrance bound for the next step. -/
theorem NewtonOrderProfiles.pair {c : Constants} {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {W : Windows} {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first n : ℕ} {p : ℝ}
    (supply : NewtonOrderProfiles c H W rate p n)
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) W first) (hp : 46 ≤ p) (hn : 70 ≤ n)
    {z : Amp} (hz : X 2 z) (hpos : 0 < normAmp z)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ {x : Amp},
      Amplitude x → (∀ m, Amplitude (weightAmp (labelWeight m) x)) →
      normAmp (weightAmp (labelWeight n) x) ≤ R → xNorm 2 (toEnergy c x - z) ≤ ρ →
      ∀ reverse, ∃ y : Amp, Amplitude y ∧ (∀ m, Amplitude (weightAmp (labelWeight m) y)) ∧
        normAmp (weightAmp (labelWeight n) y) ≤ R+2 ∧ xNorm 2 (toEnergy c y - z) ≤ ε ∧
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
  obtain ⟨y,pair,size⟩ := get hx hw hN h₁ reverse
  have h70 := (newton_lower_label hn hx (hw n)).2.trans hN
  obtain ⟨hy,hyW,hX,hY,dist,_,run⟩ :=
    use hp h70 ⟨z,rfl,h₂.trans (min_le_left _ _)⟩ pair
  refine ⟨y,hy,hyW,size,?_,fun hA budget => run hA le_rfl budget⟩
  exact (newton_arc_triangle hY hX hz).trans
    ((add_le_add dist (h₂.trans (min_le_right _ _))).trans_eq (add_halves _))

end QG.Scalar.Laboratory
