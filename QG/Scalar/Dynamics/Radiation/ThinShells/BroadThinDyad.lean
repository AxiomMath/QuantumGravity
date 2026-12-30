import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinShell
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinOrdered
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinRead
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinSchedule
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadThinRow

/-! The full signed derivative on each dyad along a local free rotation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Spectral QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (amplitude_norm_of_X)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {a C₀ : ℝ} {m : ℕ}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M) {A : CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- The derivative gains the square root of the volume of the
rotation region. The same constant works for all stages and dates. -/
theorem broad_thin_dyad (hP : P.controls) (hC₀ : 0 < C₀)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hcap : a ≤ broadThinCap c) :
    ∃ K > (0:ℝ), ∀ {i : ℕ}, m ≤ i →
      let j := d.windows.stage (scale i)
      1 ≤ ℓ j → ∀ {L : ℝ}, 0 < L → 1 ≤ L / scale i →
      ∀ {g : ℝ → Amp}, (∀ t, Amplitude (g t) ∧ X 2 (toEnergy c (g t))) →
        (∀ t k p, ‖g t k p‖ = ‖g 0 k p‖) →
        xNorm 2 (toEnergy c (g 0)) ≤ Real.sqrt (c.mass*a)/4 →
      ∀ {S : Set Space3}, MeasurableSet S → volume S < ⊤ →
      ∀ {v : Amp}, X 2 v → normAmp v ≤ 1 → (∀ k ∉ S, v k = 0) →
      HasDerivAt (fun t => newtonPoint (toEnergy c (g t))) (newtonPoint v) 0 →
      BroadThinSlope (K * broadThinCost b ℓ j * Real.sqrt (volume.real S))
        (fun t => newtonSignedValue d P (g t) L i) := by
  have ha := A.a_pos
  obtain ⟨B,C,hC,shell⟩ := broad_thin_shell ha hcap
  obtain ⟨D,hD,ordered⟩ := broad_thin_ordered c (b₀ := P.b₀) ha hC₀ B
  refine ⟨(2/a)^2 * (2 * (D*C)),by positivity,?_⟩
  intro i hi j hℓ L hL hRatio g hg hAbs hY S hS hVol v hv hn hs hd
  let β := fun j => (b j : ℝ)
  let J : {j : ℕ // P.first ≤ j} := ⟨j,(P.onset i hi).choose⟩
  let h := trialOrderedHeight (β j)
  have hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hb : 1 ≤ β j := by
    have hp : 0 < (b j : ℝ) := P.lower j J.property
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hp)
  have hr : 0 < scale i := by unfold scale; positivity
  let R := C * (ℓ j * Real.sqrt (ℓ j)) * Real.sqrt (volume.real S)
  have hR : 0 ≤ D * h * R := by unfold R; positivity
  have hRow := broad_thin_row d P hL hi hRatio hAbs hR
  have hBound : BroadThinSlope ((2/a)^2 * (2 * (D*h*R)))
      (fun t => newtonSignedValue d P (g t) L i) := by
    apply hRow
    intro hMass q hq
    have hq' : 1 ≤ q := by rcases hq with rfl | rfl <;> norm_num
    have hRead := broad_thin_read ha hL hr (amplitude_norm_of_X (hg 0).2).1
      hMass A.profiles j q h
    have hWick := newton_wick_margin ha (opening_radii hSmall).1 β ℓ j hℓ hL hr
      (hg 0).1 (hg 0).2 hY hMass q
    have hRaw := shell β ℓ j (P.start.trans J.property) hb (P.upper j J.property)
      hℓ hL hr hRatio hg hY hMass hS hVol hv hn hs hd hq'
    exact ordered (P.words J) (hP J) hRead
      (hWick.trans (half_le_self (by positivity [P.positive]))) hRaw
  apply hBound.mono
  unfold broadThinCost R h β
  exact le_of_eq (by ring)

end QG.Scalar.Dynamics.Radiation
