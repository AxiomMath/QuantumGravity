import QG.Scalar.Fields.Newton.Cubic.NewtonArcSpeed
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialControl
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! Radial control allowances for the actual Newton arc velocity. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (NewtonArcVelocity newton_energy_label newton_lower_label)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private amplitude_of_X_zero from QG.Scalar.Fields.Operators.InfraredWait

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The full Newton speed supplies the nonradial part of the arc velocity.
An order-three label bound and a positive lower squared energy suffice
uniformly over active subsets and meeting radii. -/
theorem newton_arc_velocity {N j₀ : ℕ} {c : Constants} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    {δ D b ε : ℝ} (hδ : 0 < δ) (hD : 0 < D) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (z : Bool) (s : Finset ℕ),
      (∀ i ∈ s, newtonProfileRegion w z L i) →
      ∀ (j : ℕ) {f : Amp} (hf : Amplitude f),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        normAmp (weightAmp (labelWeight 3) f) ≤ D →
        b ≤ normAmp (toEnergy c f)^2 →
        NewtonArcVelocity c L ε f (newtonCubicSpeed C w δ j s hL hf) := by
  let κ := Real.sqrt b / (4000 * Real.sqrt c.hbar * D)
  have hS := Real.sqrt_pos.mpr c.quantum
  have hκ : 0 < κ := div_pos (Real.sqrt_pos.mpr hb) (by positivity)
  filter_upwards [newton_arc_speed C hw hδ hD hκ 3, newton_arc_speed C hw hδ hD hε 0,
    newton_arc_speed C hw hδ hD hε 17, newton_arc_speed C hw hδ hD hε 70]
    with L hSpeed3 hSpeed0 hSpeed17 hSpeed70
  intro hL z s hs j f hf hfW hfD hfEnergy
  have hL₀ := zero_lt_one.trans_le hL
  have hfD₀ := (newton_lower_label (by decide : 0 ≤ 3) hf (hfW 3)).2.trans hfD
  let g := newtonCubicSpeed C w δ j s hL hf
  obtain ⟨_, _, support⟩ := newton_arc_support C w δ j s hL hs
  obtain ⟨hg, hgW, _⟩ := support hf hfW
  obtain ⟨hE₂, hEnergy⟩ := newton_energy_label c 2 hg (hgW 3)
  obtain ⟨hE₀, hLower⟩ := lower_X (by decide : 0 ≤ 2) hE₂
  have hRoot : Real.sqrt b ≤ normAmp (toEnergy c f) := by
    simpa only [Real.sqrt_sq (show 0 ≤ normAmp (toEnergy c f) from Real.sqrt_nonneg _)]
      using Real.sqrt_le_sqrt hfEnergy
  have hRelative : normAmp (toEnergy c g) ≤ L * normAmp (toEnergy c f) / 4000 := calc
    _ = xNorm 0 (toEnergy c g) := (xNorm_zero_eq_normAmp _).symm
    _ ≤ xNorm 2 (toEnergy c g) := hLower
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 3) g) := hEnergy
    _ ≤ Real.sqrt c.hbar * (L * κ * normAmp (weightAmp (labelWeight 3) f)) :=
      mul_le_mul_of_nonneg_left (hSpeed3 hL z s hs j hf hfW hfD₀) hS.le
    _ ≤ Real.sqrt c.hbar * (L * κ * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfD (by positivity)) hS.le
    _ = L * Real.sqrt b / 4000 := by
      dsimp only [κ]
      field_simp [hD.ne', hS.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRoot hL₀.le) (by norm_num)
  refine ⟨g, fun _ => 0, ?_, ?_, amplitude_of_X_zero hE₀, hRelative, ?_⟩
  · exact ae_of_all _ (fun k => by simp [g])
  · exact ae_of_all _ (fun k => by simpa only [abs_zero] using
      (show 0 ≤ L * ε * (1 + ‖k‖)^2 by positivity))
  · intro m hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨hgW 0, hSpeed0 hL z s hs j hf hfW hfD₀⟩
    · exact ⟨hgW 17, hSpeed17 hL z s hs j hf hfW hfD₀⟩
    · exact ⟨hgW 70, hSpeed70 hL z s hs j hf hfW hfD₀⟩

end QG.Scalar.Fields
