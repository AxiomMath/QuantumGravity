import QG.Scalar.Fields.Newton.Profiles.NewtonProfileProjected
import QG.Scalar.Fields.Newton.Profiles.NewtonProfilePlateaux
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileConstant
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMasks

/-! The inactive right mask on the actual placed incident input. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Laboratory (newtonColourInput newtonColourBand newtonHitPlacement newton_hit_residual_placements)
open private narrowSquare narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem placed_mask_le {c : Constants} {B : Op completedHilbert}
    (hB : NewtonColourMask c B) (s : Schedule) (L : ℝ) (f : Amp)
    (v : completedHilbert.E) (j : ℕ) (a' : Bool) (d : ℝ) :
    let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
    ‖B (newtonHitPlacement c s j a' d (newtonColourInput c L f v))‖ ≤ ‖B u‖ := by
  intro u
  let E : Spectrum completedHilbert := (base c).F.energy
  let N : Spectrum completedHilbert := (base c).F.number
  let Q := N.P (Iic (⌈L^4⌉₊ : ℝ))
  let P := E.P (newtonColourBand (L * normAmp (toEnergy c f)^2) 1)
  let M := newtonHitPlacement c s j a' d
  have hQ : Commute B Q := hB.number measurableSet_Iic
  have hP : Commute B P := hB.energy measurableSet_Icc
  have hNarrow : Commute B (E.bounded (narrowSquare c s j)) :=
    bounded_commutes_of_events E B (fun _ hI => hB.energy hI) (narrowSquare_borel c s j)
  have hM : Commute B M := by
    have hBand : Commute B (E.P (newtonColourBand d 3)) := hB.energy measurableSet_Icc
    change Commute B ((if a' then E.bounded (narrowSquare c s j) else 1) *
      E.P (newtonColourBand d 3))
    refine Commute.mul_right ?_ hBand
    cases a'
    · exact Commute.one_right B
    · exact hNarrow
  have hMnorm : ‖M‖ ≤ 1 := (newton_hit_residual_placements c s j ⌈L^4⌉₊ d a').1
  have hMove : B (M (P (Q u))) = M (P (Q (B u))) :=
    DFunLike.congr_fun ((hM.mul_right (hP.mul_right hQ)).eq) u
  change ‖B (M (P (Q u)))‖ ≤ _
  rw [hMove]
  calc
    _ ≤ ‖P (Q (B u))‖ := by simpa only [one_mul] using M.le_of_opNorm_le hMnorm (P (Q (B u)))
    _ ≤ ‖Q (B u)‖ := (fromSpectral E).contract measurableSet_Icc _
    _ ≤ _ := (fromSpectral N).contract measurableSet_Iic _

/-- Below the affine opening threshold, the exact right profile is small
on either placement of the joint-cut incident column. -/
theorem newton_global_inactive {c : Constants} {N j₀ visible : ℕ}
    {W : Windows} {cube : WickVertexCubeFamily N} {ε Ec δ a : ℝ}
    {Z : Choice c cube 25 ε j₀ W} (Y : NewtonRows Z visible Ec δ a)
    (s : Schedule) (hδ : 0 < δ) (ha : 0 < a) {b A : ℝ} (hb : 0 < b) (hA : 0 < A)
    {P : Set Amp} (hP : ∀ p ∈ P, Amplitude p ∧ 0 < normAmp p)
    (hCompact : IsCompact (ampLp '' P)) :
    ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
      Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
      (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
      Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
      ∀ {d : ℝ}, b*L ≤ d → d ≤ A*L →
        ∀ (z : Bool) (j' : ℕ), d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d →
          ∀ i, newtonRawKeep Z.window.d z j' i → r (Z.window.d+i) ≤ L^32 →
            r (Z.window.d+i) < L*(Z.window.J i)^32 →
            ∀ q ≥ (46 : ℝ), ∀ v y : completedHilbert.E,
              (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
              Graph ((completedSectors.jointEnergy c.hbar 1).power q) v y →
              ‖y‖ ≤ L^(1/4:ℝ) →
              ∀ (j : ℕ) (a' : Bool),
                let x := newtonHitPlacement c s j a' d (newtonColourInput c L f v)
                ‖Y.mask j' i x‖ ≤ 5*(L^8)⁻¹ * L^(1/4:ℝ) := by
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  let C := 8*A/c.mass
  have hC : 0 < C := by unfold C; positivity
  have hη : 0 < (1/4 : ℝ) := by norm_num
  obtain ⟨ρ,hρ,displaced⟩ := newton_profile_displaced Z.window W Y.profiles Y.masks
    hP hCompact hb hA hδ ha hη 16
  obtain ⟨σ,hσ,plateaux⟩ := newton_profile_plateaux Z.scheduled hP hCompact hδ ha hA hC
  refine ⟨min ρ σ, lt_min hρ hσ, ?_⟩
  filter_upwards [displaced, plateaux, newton_profile_stage (c := c) hb hη,
    eventually_gt_atTop (0 : ℝ)] with L hDisplaced hPlateaux stage hL
  intro p hp f hfE hClose hEnergy hf hfW hWeight d hd hUpper z j' hMeet i hi hRadius hInactive q hq v y hOpening
    hGraph hy j a' x
  have hVisible : r j' ≤ C*L := by
    rw [show C*L = 8*(A*L)/c.mass by unfold C; ring, le_div_iff₀ hMass, mul_comm (r j')]
    exact hMeet.2.trans (mul_le_mul_of_nonneg_left hUpper (by norm_num))
  have hLower := (stage Z.window z hd hMeet.1 hi hRadius).1
  have hFlat := (hPlateaux p hp hfE (hClose.trans (min_le_right _ _)) hf hEnergy.2
    (show 0 < r j' by unfold r; positivity) hVisible i hLower).1 hInactive.le
  obtain ⟨F, _, hError, _, _, T, V, hF, _⟩ :=
    hDisplaced p hp hfE (hClose.trans (min_le_left _ _)) hEnergy hf hfW hWeight hd z j' hMeet.1
      i hi hRadius
  have hZero : F = 0 := hF.trans (newton_profile_pair_zero hFlat)
  obtain ⟨u, rfl, hCore, _⟩ := newton_profile_incident c hL hq hOpening hGraph
  have hBound := hError u
  simp only [hZero, LinearMap.zero_apply, Submodule.coe_zero, map_zero, sub_zero] at hBound
  exact (placed_mask_le (Y.masks j' i) s L f u.1 j a' d).trans
    (hBound.trans (mul_le_mul_of_nonneg_left (hCore.trans hy) (by positivity)))

end QG.Scalar.Fields
