import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitDetectors
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitFollow
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLocalScale

/-! The moving-scale local turn with one position profile for the detector menus. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c} {visible : ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert}

local notation "windowStage" => (fun k : ℕ => W.stage (r k))

/-- A single distance floor suffices for the ordered comparison on all
admissible moving meeting bands and normalized incident neighborhoods. -/
theorem opening_local_turn (rotation : NewtonLocalRotation Z D) (g : Bump) (s : Schedule)
    (hidden : ∀ i, Hidden c visible (K i) 1)
    (acts : ∀ i l, visible ≤ l → ∀ m, ActsOnHidden c (outerHiddenBand_measurable c l) m (K i m l))
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (rows : NewtonRaySum Z H) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space →
      ∀ (first : ℕ) {T : Bool → ℕ → Op completedHilbert}
        {U₀ : Unitary completedHilbert completedHilbert} {B : ℝ},
        FromRows c s visible first windowStage K H (nearTest c g space) T 1 B U₀ → 0 < B →
        (∀ i, Raw c visible first windowStage (K i) (H i) 1) →
        (∀ i, ∀ᶠ d : ℝ in atTop,
          NewtonColourRawForm c s visible first windowStage (K i) (H i) (nearTest c g space) d) →
      ∀ {J : ℝ}, 0 < J → ∀ y : Amp, Amplitude y → 0 < normAmp y →
        ∃ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, 0 < b →
          ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c (b⁻¹ • f) - y) ≤ η →
          L^(-1/100 : ℝ) ≤ b →
          ∀ {A : ℝ}, L^(-1/100 : ℝ) ≤ A → A ≤ 1 →
          Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
          normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/8 : ℝ) →
          (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100 : ℝ) ≤ A →
          let d := L * normAmp (toEnergy c f)^2
          L^(99/100 : ℝ) ≤ d → d ≤ L → A*L^2 ≤ J*openingSubtractionLoad c W d →
          ∀ {v : completedHilbert.E}, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
          ‖v‖ ≤ 1 → (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/8 : ℝ)) →
          let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
          let R : Unitary completedHilbert completedHilbert := Z.inner.map
          ‖R u - U₀ u‖ ≤ L^(-9/10 : ℝ) := by
  obtain ⟨G, hG, detect⟩ := opening_hit_detectors c
  obtain ⟨space₀, prepared⟩ := newton_hit_profile rotation g s windowStage hidden acts hG
  refine ⟨space₀, ?_⟩
  intro space hSpace first T U₀ B installed hB raw form J hJ y hy hy₀
  obtain ⟨η, hη, entry⟩ := detect y hy hy₀
  refine ⟨η, hη, ?_⟩
  have pos := nearTest_position c g space first
  have hC : (0 : ℝ) ≤ 1 := zero_le_one
  have follow := opening_hit_follow (fun j P hP => ((hG j).2 P hP).1)
    (prepared space hSpace) hC hidden pos
  have tests := opening_local_tests (s := s) rotation spectators pos hC hidden raw rows hJ
  have ordered := opening_local_ordered rotation installed pos hC hB hidden raw form
  filter_upwards [entry 8, follow, tests, ordered, eventually_ge_atTop (1 : ℝ)]
    with L hit position test compare hL
  intro b hb f hfEnergy hClose hbFloor A hALo hAHi hf hW h65 hMean d hdLo hdHi hLoad v hv hvN hvG u R
  have hPower : L^(1/8 : ℝ) ≤ L^(1/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h65' := h65.trans hPower
  have hvG' : (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) := by
    obtain ⟨z, hz, hzN⟩ := hvG
    exact ⟨z, hz, hzN.trans hPower⟩
  have hPosition : OpeningLocalPosition c s visible first windowStage K (nearTest c g space) D d u := by
    refine position hf hW h65' (hMean.trans hAHi) hdLo hdHi v hvN hvG' ?_
    intro j hj
    obtain ⟨P, hP, hInput⟩ := hit hdLo hdHi hb hbFloor j hj f hf hfEnergy
      ((newton_hit_label_norm hf (hW 65)).trans h65') hClose
    exact ⟨P, hP, hInput v hv hvN⟩
  have hTests := test hALo hAHi hf hW h65' hMean hdLo hdHi hLoad hv hvN hvG' hPosition
  have h17 : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/8 : ℝ) :=
    (newton_lower_label (by decide : 17 ≤ 65) hf (hW 65)).2.trans h65
  exact compare hf hW hfEnergy h17 hvN hvG hdLo hdHi hTests

end QG.Scalar.Dynamics.Einstein
