import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingErrors
import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingGuards
import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingPlacement
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

/-! The physical global colour at both placements of every active window.
The scale of the target row is chosen once for the whole partition. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourInput newtonColourVisible newtonColourBand NewtonColourCorrection)
open private ray_count_budget from QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- Only the unguarded input and difference have to pass the spatial
test. The raw term is the original masked count-clipped row, at any
one of the meeting dyads. The scale threshold is uniform in the
fluctuation, label, central energy, colour and both dyads. -/
theorem newton_meeting_correction {c : Constants} {N q j₀ visible first : ℕ}
    {ε Ec δ a : ℝ} {W : Windows} {cube : WickVertexCubeFamily N}
    (Z : Choice c cube q ε j₀ W) (s : Schedule)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B)
    {H K : Bool → ℕ → ℕ → Op completedHilbert}
    (masked : ∀ i j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d i j)
      (fun m => H i m j))
    (spectators : ∀ i, QG.Scalar.Laboratory.NewtonRaySpectators c visible (K i))
    {C : ℝ} (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (K i) C)
    {stage : ℕ → ℕ} (growth : Tendsto stage atTop atTop)
    {near : ℕ → Op completedHilbert} (pos : Position c first near)
    (raw : ∀ i, Raw c visible first stage (K i) (H i) C)
    {A R b D : ℝ} (hA : 0 < A) (hR : 1 ≤ R) (hb : 0 < b) (hD : 0 < D) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
        ‖v‖ ≤ L^(1/4:ℝ) →
      ∀ {d : ℝ}, b*L ≤ d → d ≤ D*L →
        |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
        ∀ (i : Bool) (j' : ℕ), d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d →
          let w := newtonColourInput c L f v
          let F := H i ⌈L^4⌉₊ j'
          let T := newtonColourVisible c visible stage (K i) d ⌈L^4⌉₊
          let E : Spectrum completedHilbert := (base c).F.energy
          let P := E.P (newtonColourBand d 10)
          (∀ j ≥ first, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
            let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
            (∃ x, N (P x) ≠ 0) → ∀ x, x = w ∨ x = N w →
              let y := (F - T) x
              ‖near j x - x‖ ≤ (L^7)⁻¹ ∧ ‖near j y - y‖ ≤ L⁻¹/2) →
          NewtonColourCorrection c s visible stage (K i) (H i) near d ⌈L^4⌉₊ w F
            (L^(-31/32:ℝ)/8) := by
  have cap : 0 < (A+2)/b^2 := by positivity
  obtain ⟨d₀,guards⟩ := eventually_atTop.mp
    (newton_meeting_guards Z hU masks profiles masked spectators hC hidden growth cap)
  have errors := eventually_all.mpr fun i => newton_meeting_errors hC (hidden i) pos (raw i)
  have restore := eventually_all.mpr fun i => QG.Scalar.Laboratory.newton_colour_tests s hb hC (hidden i) pos (raw i)
  filter_upwards [eventually_ge_atTop (d₀/b), ray_count_budget hb hA,
    QG.Scalar.Laboratory.newton_ray_meeting c (eventually_ge_atTop first) hb hD,
    newton_meeting_placement c s hA hR hb hD, errors, restore]
    with L hLarge count meet place applyError applyTest
  intro f hf hfw h65 hMean v hCut hGraph hNorm d hd hUpper drift i j' hj' w F T E P spatial
  obtain ⟨k,hk,soft,gap,placements⟩ := place hf hfw h65 hMean hCut hGraph hNorm hd hUpper drift i
  obtain ⟨hn,price⟩ := count hd
  obtain ⟨first',scale'⟩ := meet hd hUpper j' hj'
  have guard := guards d (((div_le_iff₀ hb).mp hLarge).trans ((mul_comm L b).trans_le hd))
  refine applyTest i hd (placements j' w (Or.inl rfl)).1 ?_
  dsimp only [QG.Scalar.Laboratory.NewtonColourTests]
  intro j hFirst hj active x hx
  have scale := (meet hd hUpper j hj).2
  obtain ⟨hX,y,hErr,hY,hBand,hVac⟩ := placements j x hx
  obtain ⟨eq,hP,hM,hPF,hMF,hPT,hMT,_⟩ := guard j j' hj hj' i hk soft
    (scale.trans gap) (scale'.trans gap) hn price hY hBand hVac
  obtain ⟨hNear,hDiff⟩ := spatial j hFirst hj active x hx
  exact applyError i d j j' hFirst first' x y hX (finiteCount_mono hn hY)
    hErr eq hP hM hPF hMF hPT hMT hNear hDiff

end QG.Scalar.Fields
