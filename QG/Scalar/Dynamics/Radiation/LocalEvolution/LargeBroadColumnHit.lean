import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadVisibleColumn
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadVisibleShell
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadVisibleHit

/-! Combining the laboratory visible column with strict square-frequency support. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private broad_wave_mask_of_event from QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The strict lower event of the additive frequency square acts as a
contractive mask on the sector waves. -/
theorem broad_wave_frequency (c : Constants) (q : ℝ) :
    ∃ P, BroadWaveMask (fun _ k => q < ∑ i, frequency c (k i)^2) P := by
  have he : Measurable (frequency c) := measurable_const.mul measurable_norm
  let O := sharpAdditiveObservable (fun k => frequency c k ^ 2) (he.pow_const 2)
  let I := Ioi q
  have hI : MeasurableSet I := measurableSet_Ioi
  refine ⟨(O.spectral completedSectors).P I, broad_wave_mask_of_event
    (response_projection_contract (x := base c) _ hI) ?_⟩
  intro u m
  exact O.spectral_event completedSectors I hI m u

/-- The positive square-frequency cut preserves the visible laboratory
column's caps and yields shell support for the subtraction hit. -/
theorem broad_visible_column_hit (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {d B q a : ℝ},
      l^(98/100:ℝ) ≤ d → d ≤ 2*l → d/8 ≤ c.mass*B → c.mass*B ≤ 8*d →
      ∀ {u v w : completedHilbert.E} {ε : ℝ}, ‖u-v‖ ≤ ε → ‖u-w‖ ≤ ε →
      BroadHighCap (base c) (l^(1/100:ℝ)/l) a v →
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (freeTotal c.hbar k).1 ∈ Icc (d-l^(9/10:ℝ)) (d+l^(9/10:ℝ)) ∧
        (∀ i, c.hbar*‖k i‖ ≤ l^(-(57/100):ℝ)) ∧
        (∑ i, if c.hbar*‖k i‖ < (l^2)⁻¹ then c.hbar*‖k i‖ else 0) ≤ 2*l^(9/10:ℝ)) →
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
        q < ∑ i, frequency c (k i)^2) →
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ 3*ε ∧ ‖z‖ ≤ ‖v‖ ∧
        BroadHighCap (base c) (l^(1/100:ℝ)/l) a z ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ Icc (d-l^(9/10:ℝ)) (d+l^(9/10:ℝ)) ∧
          (∀ i, c.hbar*‖k i‖ ≤ l^(-(57/100):ℝ)) ∧
          (Body.energy c k ∈ Icc (B/16) (16*B) ∧
            B/32 ≤ rareReturn_outerVisibleEnergy c ((B^3)⁻¹) k ∧
            (∀ i, frequency c (k i) ≤ (Real.sqrt B)⁻¹) ∧
            q < ∑ i, frequency c (k i)^2) := by
  filter_upwards [broad_visible_shell c] with l hShell
  intro d B q a hd₀ hd₁ hB₀ hB₁ u v w ε hv hw hHigh hSupport hSquare
  obtain ⟨P, hP⟩ := broad_wave_frequency c q
  obtain ⟨hNear, hNorm, hWave⟩ := hP.join hv hw hSquare
  refine ⟨P v, hNear.trans_eq (by ring), hNorm, ?_, ?_⟩
  · intro m
    filter_upwards [hWave m, hHigh m] with k hWave hHigh σ hσ
    have hn : completedSectors.wave m (P v) k ≠ 0 := fun hz => hσ (congrFun hz σ)
    have hvNZ := (hWave hn).2
    by_contra hFail
    apply hvNZ
    funext τ
    by_contra hτ
    exact hFail (hHigh τ hτ)
  · intro m
    filter_upwards [hWave m, hSupport m] with k hWave hSupport hn
    obtain ⟨hFreq, hvNZ⟩ := hWave hn
    obtain ⟨hEnergy, hLeg, hHidden⟩ := hSupport hvNZ
    obtain ⟨hBody, hVisible, hSoft⟩ := hShell hd₀ hd₁ hB₀ hB₁ k hEnergy hHidden hLeg
    exact ⟨hEnergy, hLeg, hBody, hVisible, hSoft, hFreq⟩

end QG.Scalar.Dynamics.Radiation
