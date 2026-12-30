import QG.Scalar.Dynamics.Einstein.Transport.OrbitRotation

/-! Rotation prices on reached entries and their colour-pass images. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

/-- A reached entry predicate that survives a colour pass and supplies the
large-frequency prices on the side used by the forward comparison. -/
structure OrbitTurnPrices (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  pass : ∀ {L : ℕ → ℝ} {x y : ℕ → Amp} {j : ℕ → ℕ} {sign : Bool},
    Tendsto L atTop atTop → P L x → BroadEntry c L (fun _ => 1) x →
    OrbitPass C Z.window δ S.blocks.a j sign L x y → P L y
  price : ∀ {L : ℕ → ℝ} {x : ℕ → Amp},
    Tendsto L atTop atTop → P L x → BroadEntry c L (fun _ => 1) x →
    BroadFrequencyLarge S.design.windows L x →
    (∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n)) ≤ 1) → ∀ {j : ℕ → ℕ},
    (∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (x n))^2
      d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ RotationPrices Q (j ∘ φ) (L ∘ φ) (x ∘ φ)

variable {Q} in
/-- The forward comparison uses the incident price on the forward pass
and the reached exit price on the inverse pass. -/
theorem OrbitTurnPrices.forward {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    {L : ℕ → ℝ} {x : ℕ → Amp} (prices : OrbitTurnPrices Q P)
    (hL : Tendsto L atTop atTop) (hx : P L x) (hb : BroadEntry c L (fun _ => 1) x)
    (hSize : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n)) ≤ 1/2)
    (sign : Bool) : OrbitForward Q L x sign := by
  intro _ j y _ hPass
  cases sign
  · intro p hEntry hLarge hMeet
    refine prices.price hL (prices.pass hL hx hb hPass) hEntry hLarge ?_ hMeet
    have hFit := hPass.fit Z.scheduled hL hb
    have hIn := (orbit_entry_labels S.design.windows hL hb).1
    filter_upwards [hSize,(hFit.close 0).eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
      with n h₀ h₁
    have h := xNorm_add_le (x_sub (hFit.fitted.smooth n 0) (hIn.smooth n 0)) (hIn.smooth n 0)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add h₁ h₀).trans (by norm_num))
  · intro p hEntry hLarge hMeet
    exact prices.price hL hx hEntry hLarge (hSize.mono fun _ h => h.trans (by norm_num)) hMeet

end QG.Scalar.Dynamics.Einstein
