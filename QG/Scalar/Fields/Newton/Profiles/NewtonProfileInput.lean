import QG.Scalar.Fields.Newton.Profiles.NewtonColourRow
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInput

/-! Replacement of the joint-cut input by the displaced column on an energy window. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Recognition Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newtonColourInput newton_colour_input)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The physical window compression has the full finite count price,
uniformly in the energy ceiling and the retained row. -/
theorem newton_profile_window_norm {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows C R ρ w U →
      ∀ {B : ℕ → Op completedHilbert}, (∀ i, NewtonColourMask c (B i)) →
      ∀ {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert},
        NewtonColourAt w U B keep K →
        ∀ D ≥ (0 : ℝ), ∀ n : ℕ,
          let P' : Op completedHilbert := (base c).F.energy.P (Iic D)
          ‖P' * K n * P'‖ ≤ (n : ℝ)+1 := by
  filter_upwards [newton_colour_count_price C c R hρ hρ₀ hρ₁] with j₀ hPrice
  intro W w hW hd U hU B hB keep inst K hK D hD n P'
  refine (hK.window D hD n).norm_le fun s _ => ?_
  exact hPrice hW hd s D hD (U D) (hU D hD) B hB n

/-- On the output band, replace the joint-cut input of the physical row
by the full displaced column of its energy compression. The cutoff is
uniform over energy ceilings containing the incident and output bands. -/
theorem newton_profile_input {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {U}, NewtonColourWindows C R ρ w U →
      ∀ {b : ℝ}, 0 < b → ∀ᶠ L : ℝ in atTop,
        ∀ {B : ℕ → Op completedHilbert}, (∀ i, NewtonColourMask c (B i)) →
        ∀ {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert},
          NewtonColourAt w U B keep K →
          ∀ {f : Amp}, Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
          Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
          normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
          ∀ {v : completedHilbert.E},
            (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
            ∀ {d D : ℝ}, 0 < d → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 → 2*d ≤ D →
              let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
              let w₀ := newtonColourInput c L f v
              let P : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
              let P' : Op completedHilbert := (base c).F.energy.P (Iic D)
              let n := ⌈L^4⌉₊
              let T := P' * K n * P'
              ‖P (K n w₀ - T u)‖ ≤ (L^3)⁻¹ := by
  filter_upwards [newton_profile_window_norm C c R hρ hρ₀ hρ₁] with j₀ hPrice
  intro W w hW hw U hU b hb
  filter_upwards [newton_colour_input (c := c) hb, eventually_ge_atTop (6:ℝ)] with L hInput hL
  intro B hB keep inst K hK f hf hfW hfEnergy hfLower hfNorm v hv d D hd hClose hD u w₀ P P' n T
  let E : Spectrum completedHilbert := (base c).F.energy
  let e := L*normAmp (toEnergy c f)^2
  obtain ⟨hFixed, _, _, hErr, _⟩ := hInput hf hfW hfEnergy hfLower hfNorm hv
  have hIncident : newtonColourBand e 1 ⊆ Iic D := by
    intro x hx
    have heMax : e-d ≤ d/1000 := (abs_le.mp hClose).2
    exact hx.2.trans (show e + 1*(e/1000) ≤ D by linarith only [heMax, hD, hd])
  have hP' : P' w₀ = w₀ := by
    calc
      P' w₀ = P' (E.P (newtonColourBand e 1) w₀) := congrArg P' hFixed.symm
      _ = E.P (newtonColourBand e 1) w₀ := by
        change (E.P (Iic D) * E.P (newtonColourBand e 1)) w₀ = _
        rw [← E.inter _ _ measurableSet_Iic
          (show MeasurableSet (newtonColourBand e 1) from measurableSet_Icc), inter_eq_right.mpr hIncident]
      _ = w₀ := hFixed
  have hBand : newtonColourBand d 10 ⊆ Iic D :=
    fun _ hx => hx.2.trans (show d + 10*(d/1000) ≤ D by linarith only [hd, hD])
  have hAbsorb (x : completedHilbert.E) : P (P' x) = P x := by
    change (E.P (newtonColourBand d 10) * E.P (Iic D)) x = _
    rw [← E.inter _ _ (show MeasurableSet (newtonColourBand d 10) from measurableSet_Icc)
      measurableSet_Iic, inter_eq_left.mpr hBand]
  have hEq : P (K n w₀ - T u) = P (T (w₀-u)) := by
    simp only [T, mul_apply_eq_comp, map_sub, hP', hAbsorb]
  have hT : ‖T‖ ≤ (n:ℝ)+1 := hPrice hW hw hU hB hK D (by linarith only [hd, hD]) n
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ := zero_lt_one.trans_le hL₁
  have hCount : (n:ℝ)+1 ≤ 3*L^4 := by
    have hCeil := (Nat.ceil_lt_add_one (pow_nonneg hL₀.le 4)).le
    change (n:ℝ) ≤ L^4+1 at hCeil
    linarith [one_le_pow₀ (n := 4) hL₁]
  rw [hEq]
  calc
    ‖P (T (w₀-u))‖ ≤ ‖T (w₀-u)‖ := (fromSpectral E).contract measurableSet_Icc _
    _ ≤ ((n:ℝ)+1)*‖w₀-u‖ := T.le_of_opNorm_le hT _
    _ ≤ (3*L^4)*(2*(L^8)⁻¹) := by
      exact mul_le_mul hCount (by simpa only [norm_sub_rev w₀ u] using hErr)
        (norm_nonneg _) (by positivity)
    _ = 6*(L^4)⁻¹ := by field_simp [hL₀.ne']; ring
    _ ≤ L*(L^4)⁻¹ := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = (L^3)⁻¹ := by field_simp [hL₀.ne']

end QG.Scalar.Fields
