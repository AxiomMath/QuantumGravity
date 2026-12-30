import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalPosition
import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingCorrection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySpectralRows

/-! Restoration of the physical masked row on the full displaced input
of the Newton motion. The distance is chosen before the incident data. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Laboratory (newtonColourInput NewtonColourCorrection)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Every meeting dyad gives the same restoration budget on the original
global colour, at both placements and both orientations. The physical
rows provide the guard tests, the position tests and the count cut. -/
theorem newton_global_correction {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
      ∀ {W : Windows} {ε Ec δ a : ℝ} {Z : Choice c cube 25 ε j₀ W}
        (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
      ∀ (g : Bump) (s : Schedule), ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀,
      ∀ {P : Set Amp}, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {b A : ℝ}, 0 < b → 0 < A →
      ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
        (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
        ∀ {d : ℝ}, b*L ≤ d → d ≤ A*L → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 →
        ∀ (z : Bool) (j : ℕ), d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
        ∀ q ≥ (46:ℝ), ∀ v y : completedHilbert.E,
          (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
          Graph ((completedSectors.jointEnergy c.hbar 1).power q) v y →
          ‖y‖ ≤ L^(1/4:ℝ) →
          let n := ⌈L^4⌉₊
          NewtonColourCorrection c s visible (fun k => W.stage (r k)) (Y.K z)
            (Y.A true z) (nearTest c g space) d n (newtonColourInput c L f v)
            (Y.A true z n j) (L^(-31/32:ℝ)/8) := by
  filter_upwards [newton_global_position c cube,QG.Scalar.Laboratory.newton_ray_spectral_rows c]
    with visible spatial spectators
  filter_upwards [spatial] with j₀ position W ε Ec δ a Z Y hδ ha g s
  obtain ⟨first,hFirst⟩ := Y.raw.exists
  obtain ⟨D,hD⟩ := position Y hδ ha g s
  refine ⟨D,?_⟩
  intro space hSpace P hP hCompact b A hb hA
  let stage (k : ℕ) := W.stage (r k)
  have growth : Tendsto stage atTop atTop := W.unbounded.comp radialDyad_tendsto
  have corr := newton_meeting_correction Z s Y.windows Y.masks Y.profiles Y.masked
    (fun i => spectators Y.windows i (Y.common i)) zero_le_one Y.hidden growth
    (nearTest_position c g space first) (hFirst true) hA (R := 1) le_rfl hb hA
  obtain ⟨ρ,hρ,positions⟩ := hD space hSpace hP hCompact hb hA
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [positions,corr] with L placed correct
  intro p hp f hfE hClose hEnergy hf hfW h65 hMean d hd hUpper drift z j hj q hq v y hv hy hY n
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨u,hu,hU⟩ := powerMono hJ (by linarith : (16:ℝ) ≤ q) hy
  obtain ⟨w,hw,hW⟩ := powerMono hJ (by linarith : (0:ℝ) ≤ q) hy
  rw [← (powerZero _ v w).mp hw] at hW
  refine correct hf hfW (by rwa [one_mul]) hMean hv ⟨u,hu,hU.trans hY⟩ (hW.trans hY)
    hd hUpper drift z j hj ?_
  intro j' _ hj' _ _ x hx
  exact placed p hp hfE hClose hEnergy hf hfW h65 hd hUpper drift z j' j hj' hj q hq v y hv hy hY x hx

end QG.Scalar.Fields
