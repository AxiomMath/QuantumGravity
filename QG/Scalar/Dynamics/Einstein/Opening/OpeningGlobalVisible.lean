import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalPosition
import QG.Scalar.Dynamics.Einstein.Opening.OpeningGlobalIncident
import QG.Scalar.Dynamics.Einstein.Opening.OpeningHitScale

/-! Nearby tests for both moving-band incident placements and their visible outputs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition QG.Scalar.Laboratory
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private global_operator_test from QG.Scalar.Fields.Newton.Profiles.NewtonGlobalPosition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {visible : ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert}

/-- One distance floor serves both incident placements, their visible outputs,
and the bare displaced vector on every moving meeting band. -/
theorem opening_global_visible (W : Windows) (g : Bump) (s : Schedule)
    (hidden : ∀ i, Hidden c visible (K i) 1)
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (K i n l)) :
    ∃ space₀ : ℕ → ℝ, ∀ space ≥ space₀, ∀ y : Amp, Amplitude y → 0 < normAmp y →
      ∃ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {b : ℝ}, 0 < b →
        ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c (b⁻¹ • f) - y) ≤ η →
        L^(-1/100 : ℝ) ≤ b →
        let d := L*b^2
        L^(99/100 : ℝ) ≤ d → d ≤ L →
        1 ≤ (W.stage (d/(8*c.mass)) : ℝ)^(23/32 : ℝ)*b^2 →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
        normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
        |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
        ∀ j, d/8 ≤ c.mass*r j ∧ c.mass*r j ≤ 8*d →
        ∀ i : Bool, ∀ v : completedHilbert.E,
          (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8 : ℝ))) v = v →
          (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
          ‖v‖ ≤ L^(1/4 : ℝ) →
          let n := ⌈L^4⌉₊
          let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
          let w := newtonColourInput c L f v
          let E : Spectrum completedHilbert := (base c).F.energy
          let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
          let T := newtonColourVisible c visible (fun k => W.stage (r k)) (K i) d n
          let near := nearTest c g space j
          ‖near u - u‖ ≤ 3 * (L^7)⁻¹ ∧
          ∀ x, x = w ∨ x = N w →
            ‖near x - x‖ ≤ (L^7)⁻¹ ∧ ‖near (T x) - T x‖ ≤ L⁻¹/4 := by
  obtain ⟨G, hG, incident⟩ := opening_global_incident c
  let stage (k : ℕ) := W.stage (r k)
  obtain ⟨space₀, distance⟩ := newton_global_visible g s stage hidden acts hG
  refine ⟨space₀, ?_⟩
  intro space hSpace y hy hy₀
  obtain ⟨jmin, detected⟩ := eventually_atTop.mp (distance space hSpace)
  obtain ⟨η, hη, _, _, hit⟩ := incident s y hy hy₀
  refine ⟨η, hη, ?_⟩
  filter_upwards [hit W, opening_hit_scale c jmin, newton_global_visible_transfer stage hidden,
    eventually_ge_atTop (2 : ℝ)] with L select scale transfer hL
  intro b hb f hEnergy hClose hbLo d hdLo hdHi hLoad hf hWeights hLower h17 hDrift j hMeet i
  obtain ⟨hj, _, _, _, hCount, hInv, _⟩ := scale hdLo hdHi j hMeet
  obtain ⟨m, _, hmj, _, R, hR, placed⟩ :=
    select hb hbLo hdLo hdHi hLoad j hMeet f hf hWeights hEnergy hClose hLower h17 hDrift
  intro v hvBand hvGraph hvNorm n u w E N T near
  obtain ⟨hw, place⟩ := placed v hvBand hvGraph hvNorm
  have hL₀ := zero_lt_two.trans_le hL
  have hu : ‖u‖ ≤ L^(1/4 : ℝ) := by
    simpa only [u, LinearIsometryEquiv.norm_map] using hvNorm
  have hNear := (nearTest_position c g space 0).contract j (Nat.zero_le j)
  have spatial (x : completedHilbert.E) (hx : x = w ∨ x = N w) :
      ‖near x - x‖ ≤ (L^7)⁻¹ ∧ ‖near (T x) - T x‖ ≤ L⁻¹/4 := by
    obtain ⟨hxCount, _, _, a, _, hxR, _⟩ := place x hx
    let X := newtonHitPlacement c s j a d * (R * newtonHitQ n)
    have hz : finiteCount (base c) n (X u) :=
      DFunLike.congr_fun ((((hG m j).2 R hR).placement c s j n a).count d) u
    obtain ⟨hX, hT⟩ := detected j hj m hmj n hCount i R hR d hMeet a
    exact transfer d j i (nearTest c g space) hNear x (X u) hxCount hz hxR
      (global_operator_test hL₀ hX hInv hu) (global_operator_test hL₀ hT hInv hu)
  have hwNear := (spatial w (Or.inl rfl)).1
  have huNear : ‖near u - u‖ ≤ 3 * (L^7)⁻¹ := by
    have hNearSub : ‖near u - near w‖ ≤ ‖u - w‖ := by
      rw [← map_sub]
      exact hNear (u-w)
    have hPrice : 4 * (L^8)⁻¹ ≤ 2 * (L^7)⁻¹ := calc
      _ ≤ (2*L) * (L^8)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
    calc
      _ ≤ ‖near u - near w‖ + (‖near w - w‖ + ‖w - u‖) :=
        (norm_sub_le_norm_sub_add_norm_sub (near u) (near w) u).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (near w) w u))
      _ ≤ _ := by rw [norm_sub_rev w u]; linarith only [hNearSub, hwNear, hw, hPrice]
  exact ⟨huNear, spatial⟩

end QG.Scalar.Dynamics.Einstein
